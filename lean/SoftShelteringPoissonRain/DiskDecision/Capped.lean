import SoftShelteringPoissonRain.DiskDecision.LogCost
import SoftShelteringPoissonRain.DiskDecision.Bounds

/-! # The truncated mean of the first decision time grows logarithmically -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


def survival (z : Point) (t : ℝ) :=
  (law plane).real {ω | ENNReal.ofReal t < decisionAt z ω}

def capped (z : Point) (T : ℝ) (ω : Sample) :=
  (min (decisionAt z ω) (ENNReal.ofReal T)).toReal

theorem survival_meas (z) : Measurable (survival z) := by
  have hm : Antitone (survival z) := fun _ _ h => measureReal_mono
    (fun _ ht => lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h) ht)
  exact hm.measurable

theorem survival_unit (z t) : survival z t ∈ Icc (0:ℝ) 1 :=
  ⟨measureReal_nonneg,measureReal_le_one⟩

theorem capped_integrable (z : Point) {T : ℝ} (ht : 0 ≤ T) :
    Integrable (capped z T) (law plane) := by
  have hm : Measurable (capped z T) :=
    ((decision_meas z).min measurable_const).ennreal_toReal
  apply Integrable.of_bound hm.aestronglyMeasurable T
  filter_upwards with ω
  rw [capped,Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right _ _)).trans_eq
    (ENNReal.toReal_ofReal ht)

theorem capped_integral (z : Point) {T : ℝ} (ht : 0 < T) :
    (∫ ω, capped z T ω ∂law plane) = ∫ t in (0:ℝ)..T, survival z t := by
  have hm : Measurable (capped z T) :=
    ((decision_meas z).min measurable_const).ennreal_toReal
  have hn : 0 ≤ᵐ[law plane] capped z T := Eventually.of_forall fun _ => ENNReal.toReal_nonneg
  have ha : Antitone (fun t : ℝ => law plane {ω | t < capped z T ω}) :=
    fun _ _ h => measure_mono fun _ hh => lt_of_le_of_lt h hh
  rw [integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable,
    lintegral_eq_lintegral_meas_lt _ hn hm.aemeasurable,← integral_toReal
      ha.measurable.aemeasurable (Eventually.of_forall fun _ => measure_lt_top _ _),
    intervalIntegral.integral_of_le ht.le,← setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← Ioi_inter_Iio,inter_comm,← Measure.restrict_restrict measurableSet_Iio,
    ← integral_indicator measurableSet_Iio]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t h
  have he (ω : Sample) : t < capped z T ω ↔
      ENNReal.ofReal t < decisionAt z ω ∧ t < T := by
    have hf : min (decisionAt z ω) (ENNReal.ofReal T) ≠ ⊤ :=
      (lt_of_le_of_lt (min_le_right _ _) ENNReal.ofReal_lt_top).ne
    rw [capped,← ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt h) hf,lt_min_iff,
      ENNReal.ofReal_lt_ofReal_iff ht]
  by_cases hb : t < T
  · rw [indicator_of_mem (show t ∈ Iio T from hb)]
    simp only [he,hb,and_true,survival,measureReal_def]
  · rw [indicator_of_notMem (show t ∉ Iio T from hb)]
    simp [he,hb]

theorem capped_log :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z T, exp 1 ≤ T →
      (∫ ω, capped z T ω ∂law plane) ∈ Icc (c * log T) (C * log T) := by
  obtain ⟨c,C,hc,hC,h⟩ := decision_bounds
  refine ⟨c,C+1,hc,by positivity,fun z T ht => ?_⟩
  have h₁ := (one_lt_exp_iff.mpr zero_lt_one).le.trans ht
  have h₂ := zero_lt_one.trans_le h₁
  have h₃ : 1 ≤ log T := (le_log_iff_exp_le h₂).mpr ht
  have he (t : ℝ) (ht' : 1 ≤ t) : survival z t ∈ Icc (c/t) (C/t) := by
    rw [survival,(h z t ht').1]
    exact (h z t ht').2
  have hm := survival_meas z
  have hs := unit_interval hm zero_le_one (fun x _ => survival_unit z x)
  have hu := intervalIntegral.integral_mono_on zero_le_one hs (intervalIntegrable_const (c := 1))
    (fun x _ => (survival_unit z x).2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hu
  have hl := intervalIntegral.integral_nonneg (μ := volume) zero_le_one
    (fun x _ => (survival_unit z x).1)
  obtain ⟨ha,hb⟩ := log_cost hm (fun t _ => survival_unit z t) he h₁
  rw [capped_integral z h₂,← intervalIntegral.integral_add_adjacent_intervals hs
    (unit_interval hm h₁ (fun x _ => survival_unit z x))]
  constructor <;> linarith only [ha,hb,hl,hu,h₃]

end RsaFormal.ForceFront.DiskDecision
