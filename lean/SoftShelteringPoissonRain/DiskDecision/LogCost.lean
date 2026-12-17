import SoftShelteringPoissonRain.DiskDecision.Prediction

/-! # Integrating inverse-time comparisons from the unit cut -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {f : ℝ → ℝ} {a b T c C : ℝ}

theorem unit_interval (hm : Measurable f) (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, f t ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable f volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
  apply IntegrableOn.of_bound measure_Icc_lt_top hm.aestronglyMeasurable 1
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_of_nonneg (h t ht).1]
  exact (h t ht).2

theorem harmonic_integrable (c : ℝ) (ht : 1 ≤ T) :
    IntervalIntegrable (fun t => c/t) volume 1 T := by
  have hm : ContinuousOn (fun t : ℝ => c / t) (Icc 1 T) :=
    continuousOn_const.div continuousOn_id (fun _ h => (zero_lt_one.trans_le h.1).ne')
  exact hm.intervalIntegrable_of_Icc ht

theorem harmonic_cost (c : ℝ) (ht : 1 ≤ T) :
    ∫ t in (1:ℝ)..T, c/t = c*log T := by
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul,integral_inv_of_pos zero_lt_one
    (zero_lt_one.trans_le ht),div_one]

theorem log_cost (hm : Measurable f) (hf : ∀ t, 1 ≤ t → f t ∈ Icc (0:ℝ) 1)
    (h : ∀ t, 1 ≤ t → f t ∈ Icc (c/t) (C/t)) (ht : 1 ≤ T) :
    (∫ t in (1:ℝ)..T, f t) ∈ Icc (c*log T) (C*log T) := by
  have hi := unit_interval hm ht (fun x hx => hf x hx.1)
  rw [← harmonic_cost c ht,← harmonic_cost C ht]
  exact ⟨intervalIntegral.integral_mono_on ht (harmonic_integrable c ht) hi
    fun t h₁ => (h t h₁.1).1,
    intervalIntegral.integral_mono_on ht hi (harmonic_integrable C ht)
    fun t h₁ => (h t h₁.1).2⟩

theorem log_diverges (hm : Measurable f) (hf : ∀ t, 1 ≤ t → f t ∈ Icc (0:ℝ) 1)
    (hc : 0 < c) (h : ∀ t, 1 ≤ t → c/t ≤ f t) :
    Tendsto (fun T => ∫ t in (1:ℝ)..T, f t) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_log_atTop.const_mul_atTop hc)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T ht
  rw [← harmonic_cost c ht]
  exact intervalIntegral.integral_mono_on ht (harmonic_integrable c ht)
    (unit_interval hm ht (fun x hx => hf x hx.1)) fun t h₁ => h t h₁.1

theorem risk_unit (z : Point) (t : ℝ) (ht : 1 ≤ t) : bayesRisk z t ∈ Icc (0:ℝ) 1 := by
  obtain ⟨h₁,_,_⟩ := prediction_chain z (zero_le_one.trans ht)
  have hp := (div_pos (div_pos (bandConstant_pos zero_lt_one) (by norm_num : (0:ℝ) < 576))
    (zero_lt_one.trans_le ht))
  exact ⟨hp.le.trans (prediction_floor z ht).1,h₁.trans measureReal_le_one⟩

theorem disagreement_unit (z : Point) (t : ℝ) (_ht : 1 ≤ t) :
    disagreement z t ∈ Icc (0:ℝ) 1 :=
  ⟨measureReal_nonneg,measureReal_le_one⟩

/-- Ordinary finite time integrals also tend to infinity, using only the floor. -/
theorem prediction_integrals (z : Point) :
    Tendsto (fun T => ∫ t in (1:ℝ)..T, bayesRisk z t) atTop atTop ∧
    Tendsto (fun T => ∫ t in (1:ℝ)..T, disagreement z t) atTop atTop := by
  have hc := div_pos (bandConstant_pos zero_lt_one) (by norm_num : (0:ℝ) < 576)
  exact ⟨log_diverges (bayesRisk_meas z) (risk_unit z) hc fun _ ht => (prediction_floor z ht).1,
    log_diverges (disagreement_meas z) (disagreement_unit z) hc fun _ ht =>
      (prediction_floor z ht).2⟩

end RsaFormal.ForceFront.DiskDecision
