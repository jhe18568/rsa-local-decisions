import SoftShelteringPoissonRain.Pocket.Band

/-! # An inverse-time lower bound even with both posterior probabilities bounded away from zero -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {t T : ℝ}

def bandConstant (t : ℝ) := (jacobianFactor t).toReal * (1-exp (-(π/64))) / 144

theorem bandConstant_pos (ht : 0 < t) : 0 < bandConstant t :=
  div_pos (mul_pos (jacobianFactor_pos ht)
    (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))))) (by norm_num)

theorem bandConstant_value (ht : 0 < t) :
    bandConstant t = exp (-(9*π*t)) * t^6 * (1-exp (-(π/64))) / (23040*50^9) := by
  rw [bandConstant,jacobianFactor_real ht]
  ring

theorem band_comparison (ht : 0 ≤ t) (T : ℝ) :
    band T (1/48) ≤ band (T-t) (1/48) := by
  have hc (u : ℝ) : Continuous (fun s => s * gaussian u s) := by unfold gaussian; fun_prop
  apply intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1/48)
    ((hc T).intervalIntegrable _ _) ((hc (T-t)).intervalIntegrable _ _)
  intro s hs
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left (sub_le_self T ht) (by positivity)))) hs.1

theorem family_tail (z : Point) (cross : Bool) (ht : 0 < t) (hT : t ≤ T) (hh : 1 ≤ T) :
    bandConstant t / T ≤ (law plane).real (longWait z cross t T) := by
  have hp := ht.trans_le hT
  refine (le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (band_comparison ht.le T) (by positivity : 0 ≤ π/2))
    ENNReal.toReal_nonneg)).trans (family_mixture z cross ht hT)
  rw [band_delay hp,bandConstant,div_div,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sub_le_sub_left (exp_le_exp.mpr (neg_le_neg
    (by nlinarith [mul_le_mul_of_nonneg_left hh pi_pos.le]))) _

theorem band_tail (z : Point) (ht : 0 < t) (hT : t ≤ T) (hh : 1 ≤ T) :
    bandConstant t / T ≤ (law plane).real (longWait z true t T) :=
  family_tail z true ht hT hh

def balanced (z : Point) (T : ℝ) :=
  {ω | forecast z T ω ∈ Icc (1/576:ℝ) (1-1/576)}

theorem balanced_meas (z T) : MeasurableSet[poseInfo z T] (balanced z T) :=
  measurableSet_Icc.preimage (forecast_adapted z T)

theorem balanced_sub (z T) : balanced z T ⊆ uncertain z T :=
  fun _ h => ⟨lt_of_lt_of_le (by norm_num) h.1,lt_of_le_of_lt h.2 (by norm_num)⟩

theorem long_crossing (z : Point) (ht : 0 < t) (hT : t ≤ T) :
    longWait z true t T ≤ᵐ[law plane] balanced z T := by
  filter_upwards [crossing_forecast z ht,pending_endpoints z] with ω hc hd
  rintro ⟨hp,h⟩
  obtain ⟨_,a,_,_,_,hu⟩ := hc hp
  have he := (ENNReal.ofReal_lt_iff_lt_toReal (ht.le.trans hT) hd.2.1.ne).mp h
  exact (hu T ⟨hT,he⟩).2.2.1

theorem balanced_tail (z : Point) (ht : 0 < t) (hT : t ≤ T) (hh : 1 ≤ T) :
    bandConstant t / T ≤ (law plane).real (balanced z T) ∧
    (law plane).real (balanced z T) ≤ (law plane).real (bothGiven z (rainHistory T)) := by
  have he := (uncertain_ae z (ht.le.trans hT)).trans
    (both_given_history z (ht.le.trans hT)).1.symm
  exact ⟨(band_tail z ht hT hh).trans
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (long_crossing z ht hT))),
    (measureReal_mono (balanced_sub z T)).trans_eq (measureReal_congr he)⟩

end RsaFormal.ForceFront.Pocket
