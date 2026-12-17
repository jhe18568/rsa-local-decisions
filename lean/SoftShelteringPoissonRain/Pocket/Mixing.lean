import SoftShelteringPoissonRain.Pocket.BandTail

/-! # Infinite mixed means inside each six-disk family alone -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {t : ℝ}

theorem protected_positive (z : Point) (cross : Bool) (ht : 0 < t) :
    0 < law plane (protection z cross t) := by
  have h := family_tail z cross ht (le_max_left t 1) (le_max_right t 1)
  have he := (div_pos (bandConstant_pos ht) (lt_max_of_lt_left ht)).trans_le h
  exact (ENNReal.toReal_pos_iff.mp he).1.trans_le (measure_mono inter_subset_left)

/-- Integrating the reciprocal rate already diverges within the
chosen six-drop family. Every actual hole has positive finite rate. -/
theorem reciprocal_diverges (z : Point) (cross : Bool) (ht : 0 < t) :
    (∫⁻ ω in protection z cross t, ENNReal.ofReal (1 / openingRate z t ω) ∂law plane) = ⊤ := by
  let k := bandConstant t / (1+t)
  have hk : 0 < k := div_pos (bandConstant_pos ht) (by positivity)
  have h (u : ℝ) (hu : 1 ≤ u) : ENNReal.ofReal (k/u) ≤ law plane (longWait z cross t (u+t)) := by
    have hu' := zero_lt_one.trans_le hu
    have he : k/u ≤ (law plane).real (longWait z cross t (u+t)) := by
      unfold k
      rw [div_div]
      refine le_trans ?_ (family_tail z cross ht (by linarith) (by linarith))
      exact div_le_div_of_nonneg_left (bandConstant_pos ht).le (by positivity)
        (by nlinarith [mul_le_mul_of_nonneg_left hu ht.le])
    have h' := ENNReal.ofReal_le_ofReal he
    rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at h'
  have hm := rate_layers z cross ht (B := univ) (by exact @MeasurableSet.univ _ (rainHistory t))
  simp only [univ_inter] at hm
  rw [hm]
  apply top_unique
  rw [← inverse_tail hk]
  exact (setLIntegral_mono' measurableSet_Ioi fun u hu => h u (le_of_lt hu)).trans
    (lintegral_mono_set (Ioi_subset_Ioi zero_le_one))

theorem protected_diverges (z : Point) (cross : Bool) (ht : 0 < t) :
    (∫⁻ ω in protection z cross t, clock z cross ω - ENNReal.ofReal t ∂law plane) = ⊤ := by
  have h := history_clock_mean z cross ht (B := univ) (by exact @MeasurableSet.univ _ (rainHistory t))
  rw [univ_inter,reciprocal_diverges z cross ht] at h
  exact h

theorem crossing_diverges (z : Point) :
    (∫⁻ ω, decisionAt z ω ∂law plane) = ⊤ := by
  apply top_unique
  rw [← protected_diverges z true zero_lt_one]
  exact lintegral_mono' Measure.restrict_le_self fun _ => tsub_le_self

end RsaFormal.ForceFront.Pocket
