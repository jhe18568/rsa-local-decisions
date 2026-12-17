import SoftShelteringPoissonRain.DiskDecision.LogCost
import SoftShelteringPoissonRain.DiskDecision.Bounds

/-! # Two-sided forecasts on the same inverse-time scale as the decision tail -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


/-- This is the only new ingredient needed beyond the lower-bound results
in Prediction and LogCost. The constants work at every preassigned z. -/
theorem prediction_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z t, 1 ≤ t →
      c/t ≤ bayesRisk z t ∧ bayesRisk z t ≤ disagreement z t ∧
      disagreement z t ≤ 2 * bayesRisk z t ∧ 2 * bayesRisk z t ≤ (law plane).real (pending z t) ∧
      (law plane).real (pending z t) ≤ C/t := by
  obtain ⟨C,hC,h⟩ := disk_upper
  refine ⟨bandConstant 1 / 576,C,div_pos (bandConstant_pos zero_lt_one) (by norm_num),
    hC,fun z t ht => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := prediction_chain z (zero_le_one.trans ht)
  exact ⟨(prediction_floor z ht).1,h₁,h₂,h₃,(h z t (zero_lt_one.trans_le ht)).1⟩

theorem prediction_logs :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z T, 1 ≤ T →
      (∫ t in (1:ℝ)..T, bayesRisk z t) ∈ Icc (c*log T) (C*log T) ∧
      (∫ t in (1:ℝ)..T, disagreement z t) ∈ Icc (c*log T) (C*log T) := by
  obtain ⟨c,C,hc,hC,h⟩ := prediction_bounds
  refine ⟨c,C,hc,hC,fun z T ht => ⟨log_cost (bayesRisk_meas z) (risk_unit z) ?_ ht,
    log_cost (disagreement_meas z) (disagreement_unit z) ?_ ht⟩⟩
  all_goals
    intro t h₁
    obtain ⟨hl,hm,hh,hp,hu⟩ := h z t h₁
    constructor <;> linarith only [hl,hm,hh,hp,hu]

end RsaFormal.ForceFront.DiskDecision
