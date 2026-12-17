import SoftShelteringPoissonRain.Fluctuation.Modulus.Average

/-! # Translates of a C¹ approximant controlled by its true Euclidean gradient -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Variation

def gradNorm (f : Point → ℝ) (x : Point) := length (fderiv ℝ f x)

def proj (f : Point → ℝ) (v x : Point) := |fderiv ℝ f x v|

structure Smooth (f : Point → ℝ) : Prop where
  C1 : ContDiff ℝ 1 f
  int : Integrable f
  gradient : Integrable (gradNorm f)

variable {f : Point → ℝ}

theorem delta_int (hf : Integrable f) (v : Point) : Integrable (delta f v) :=
  (((measurePreserving_add_right volume v).integrable_comp_of_integrable hf).sub hf).abs

theorem line (hf : Smooth f) (v x : Point) :
    delta f v x ≤ ∫ t in Ioc (0:ℝ) 1, proj f v (x+t • v) := by
  let l := fun t : ℝ => x+t • v
  have hl (t) : HasDerivAt l v t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const v).const_add x)
  have hc := hf.C1.continuous_fderiv (by simp)
  have he (t) : HasDerivAt (fun s => f (l s)) (fderiv ℝ f (l t) v) t :=
    ((hf.C1.differentiable (by simp)) (l t)).hasFDerivAt.comp_hasDerivAt t (hl t)
  have hg : Continuous fun t => fderiv ℝ f (l t) v := by
    apply Continuous.clm_apply (hc.comp _) continuous_const
    unfold l; fun_prop
  have h := intervalIntegral.norm_integral_le_integral_norm (f := fun t => fderiv ℝ f (l t) v)
    (μ := volume) (zero_le_one' ℝ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => he t)
    (hg.intervalIntegrable _ _),intervalIntegral.integral_of_le zero_le_one] at h
  simpa only [l,one_smul,zero_smul,add_zero,Real.norm_eq_abs,delta,proj] using h

theorem proj_int (hf : Smooth f) (v : Point) : Integrable (proj f v) := by
  have hc := hf.C1.continuous_fderiv (by simp)
  have hm : Continuous (proj f v) := (hc.clm_apply continuous_const).abs
  refine (hf.gradient.const_mul (euclid v 0)).mono' hm.aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  rw [proj,Real.norm_eq_abs,abs_abs]
  exact apply_le _ _

theorem shift_int (g : Point → ℝ) (hg : Integrable g) (v : Point) :
    Integrable (Function.uncurry fun t : ℝ => fun x => g (x+t • v))
      ((volume.restrict (Ioc 0 1)).prod volume) := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; finiteness)
  have h : MeasurePreserving (fun p : ℝ × Point => (p.1,p.2+p.1 • v))
      (μ.prod volume) (μ.prod volume) :=
    (MeasurePreserving.id μ).skew_product (g := fun t x => x+t • v)
      (by unfold Function.uncurry; fun_prop)
      (Eventually.of_forall fun t => (measurePreserving_add_right volume (t • v)).map_eq)
  exact h.integrable_comp_of_integrable (hg.comp_snd μ)

theorem smooth_bound (hf : Smooth f) (v : Point) :
    distance f v ≤ ∫ x, proj f v x := by
  have h := shift_int _ (proj_int hf v) v
  have he (t : ℝ) : (∫ x, proj f v (x+t • v)) = ∫ x, proj f v x :=
    integral_add_right_eq_self _ _
  refine (integral_mono (delta_int hf.int v) h.integral_prod_right (line hf v)).trans_eq ?_
  simp only [Function.uncurry_apply_pair]
  rw [← integral_integral_swap h]
  simp [he,Real.volume_real_Ioc]

end Variation

end RsaFormal.ForceFront.Fluctuation
