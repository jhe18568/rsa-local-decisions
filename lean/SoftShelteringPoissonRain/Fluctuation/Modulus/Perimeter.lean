import SoftShelteringPoissonRain.Fluctuation.Modulus.Smooth

/-! # Finite perimeter by L¹ relaxation, with no prescribed translation modulus -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Real

namespace Variation

variable {f g : Point → ℝ}

theorem mixed_int (hf : Smooth f) (v : Point) :
    Integrable (Function.uncurry fun θ => proj f (spin θ v)) (orientMeasure.prod volume) := by
  have hc := hf.C1.continuous_fderiv (by simp)
  have hs : Continuous fun z : ℝ × Point => spin z.1 v := by
    unfold spin RigidMotion2D.apply; fun_prop
  have hm : Continuous (Function.uncurry fun θ => proj f (spin θ v)) :=
    ((hc.comp continuous_snd).clm_apply hs).abs
  refine ((hf.gradient.const_mul (euclid v 0)).comp_snd orientMeasure).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Function.uncurry_apply_pair,proj,Real.norm_eq_abs,abs_abs]
  exact directional_le _ _ _

theorem translation_triangle (hf : Integrable f) (hg : Integrable g) (v : Point) :
    distance f v ≤ 2*(∫ x, |f x-g x|) + distance g v := by
  let e := fun x => |f x-g x|
  have he : Integrable e := (hf.sub hg).abs
  have hv : Integrable (fun x => e (x+v)) := (measurePreserving_add_right volume v).integrable_comp_of_integrable he
  have hh : (∫ x, e (x+v) + e x + delta g v x) = 2*(∫ x, e x) + distance g v := by
    rw [integral_add (f := fun x => e (x+v)+e x) (hv.add he) (delta_int hg v),integral_add hv he]
    simp only [integral_add_right_eq_self,distance,two_mul]
  refine le_trans (integral_mono (delta_int hf v) ((hv.add he).add (delta_int hg v)) ?_) hh.le
  intro x
  simp only [Pi.add_apply,delta,e]
  linarith only [abs_sub_le (f (x+v)) (g (x+v)) (f x),abs_sub_le (g (x+v)) (g x) (f x),
    abs_sub_comm (f x) (g x)]

theorem smooth_average (hf : Smooth f) (v : Point) :
    (∫ θ, ∫ x, proj f (spin θ v) x ∂volume ∂orientMeasure) =
      2/π * euclid v 0 * ∫ x, gradNorm f x := by
  rw [integral_integral_swap (mixed_int hf v)]
  simp only [proj,average,gradNorm,integral_const_mul]

theorem material_int (S : Scene) : Integrable (mark (interior S.K)) :=
  (integrableOn_const (C := (1:ℝ)) (interior_finite S)).integrable_indicator
    isOpen_interior.measurableSet

theorem smooth_compare (S : Scene) (hf : Smooth f) (x y : Point) :
    shiftMass S x y ≤ 2*(∫ u, |mark (interior S.K) u - f u|) +
      2/π * euclid (y-x) 0 * ∫ u, gradNorm f u := by
  let e := 2*(∫ u, |mark (interior S.K) u - f u|)
  have h := (mixed_int hf (y-x)).integral_prod_left
  rw [body_coordinates,← smooth_average hf]
  refine le_trans (integral_mono (profile_int S x y) ((integrable_const e).add h)
    (fun θ => (translation_triangle (material_int S) hf.int _).trans
      (add_le_add le_rfl (smooth_bound hf _)))) ?_
  rw [integral_add' (integrable_const e) h,integral_const,probReal_univ,one_smul]
  exact le_rfl

end Variation

/-- P bounds the relaxed Euclidean perimeter. This is the smooth L¹
relaxation definition of the total variation of the indicator. No
difference quotient or angular estimate is part of this definition. -/
def PerimeterLE (H : Set Point) (P : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ f : Point → ℝ, Variation.Smooth f ∧
    (∫ x, |Variation.mark H x - f x|) ≤ ε ∧ (∫ x, Variation.gradNorm f x) ≤ P+ε

theorem PerimeterLE.nonneg {H : Set Point} {P : ℝ} (h : PerimeterLE H P) : 0 ≤ P := by
  by_contra! hn
  obtain ⟨f,_,_,hg⟩ := h (-P/2) (by linarith)
  have hp : 0 ≤ ∫ x, Variation.gradNorm f x := integral_nonneg fun _ => euclid_nn _ _
  linarith

end RsaFormal.ForceFront.Fluctuation
