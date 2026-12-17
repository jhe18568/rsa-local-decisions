import SoftShelteringPoissonRain.Fluctuation.Boundary.Rows

/-! # Surface order variance change when shaving off the outer band -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open ProbabilityTheory

namespace Edge

variable {S : Scene} {C : Set Pose} {d t : ℝ} {m : ℕ} {W I : Set Point}

def total (S : Scene) (T : ℝ≥0∞) (C : Set Pose) (W V : Set Point) :=
  ∫ x in W, ∫ y in V, pair S T C x y

theorem total_symm (S : Scene) (T) (hc : MeasurableSet C)
    (hf : volume W ≠ ∞) (hi : volume I ≠ ∞) :
    total S T C W I = total S T C I W := by
  have : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.mpr hf
  have : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.mpr hi
  unfold total
  rw [integral_integral_swap (pair_int S T hc (volume.restrict W) (volume.restrict I))]
  exact integral_congr_ae (Eventually.of_forall fun _ =>
    integral_congr_ae (Eventually.of_forall fun _ => cov_sym _ _))

theorem slice_cost (hd : 0 < d) (hr : enclosing S (d/2)) (hm : start S d t m)
    (hc : MeasurableSet C) (hs : C ⊆ plane) (T)
    (hf : volume W ≠ ∞) (hi : MeasurableSet I) (hiw : I ⊆ W)
    {V : Set Point} (hv : volume V ≠ ∞) :
    |total S T C W V - total S T C I V| ≤ volume.real (W \ I) * rowBudget d m := by
  have : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.mpr hf
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.mpr hv
  have h : IntegrableOn (fun x => ∫ y in V, pair S T C x y) W :=
    (pair_int S T hc (volume.restrict W) (volume.restrict V)).integral_prod_left
  unfold total
  rw [← setIntegral_sdiff hi h hiw,← Real.norm_eq_abs]
  exact (norm_setIntegral_le_of_norm_le_const
    (lt_top_iff_ne_top.mpr (measure_ne_top_of_subset sdiff_subset hf))
    (fun x _ => row_part hd hr hm hc hs T x V)).trans_eq (mul_comm _ _)

theorem nested (hd : 0 < d) (hr : enclosing S (d/2)) (hm : start S d t m)
    (hc : MeasurableSet C) (hs : C ⊆ plane) (T)
    (hf : volume W ≠ ∞) (hi : MeasurableSet I) (hiw : I ⊆ W) :
    |variance (readout S T C W) storm - variance (readout S T C I) storm| ≤
      2 * volume.real (W \ I) * rowBudget d m := by
  have hi' := measure_ne_top_of_subset hiw hf
  rw [readout_variance _ _ hc hf,readout_variance _ _ hc hi']
  refine (abs_sub_le _ (total S T C I W) _).trans ?_
  have h₁ := slice_cost hd hr hm hc hs T hf hi hiw hf
  have h₂ := slice_cost hd hr hm hc hs T hf hi hiw hi'
  rw [total_symm _ _ hc hf hi'] at h₂
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end Edge

end RsaFormal.ForceFront.Fluctuation
