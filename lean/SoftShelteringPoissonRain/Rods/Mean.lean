import SoftShelteringPoissonRain.Rods.Coverage

/-! # Mean first decision time without assuming a large-time expansion -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

open scoped Topology

theorem survival_nn {t : ℝ} (ht : 0 ≤ t) : 0 ≤ survival t :=
  mul_nonneg (by linarith [exp_le_one_iff.mpr (neg_nonpos.mpr ht)]) (F_pos _).le

theorem decision_finite (z : ℝ) : ∀ᵐ ω ∂storm, decisionAt z ω < ⊤ := by
  rw [ae_iff,← measureReal_eq_zero_iff]
  apply le_antisymm _ measureReal_nonneg
  have h : Tendsto (fun t => 2*F t) atTop (𝓝 0) := by simpa using F_limit.const_mul 2
  apply ge_of_tendsto h
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  refine le_trans (measureReal_mono (μ := storm) (s₂ := {ω | ENNReal.ofReal t < decisionAt z ω}) ?_) ?_
  · intro ω hn
    have he : decisionAt z ω = ⊤ := top_unique (not_lt.mp hn)
    rw [mem_ofPred_eq,he]
    exact ENNReal.ofReal_lt_top
  · rw [decision_tail z ht]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (exp_pos _).le) (F_pos _).le

def meanUpTo (t : ℝ) := (3/2:ℝ)*primitive t - t*F t/2

@[fun_prop] theorem mean_cont : Continuous meanUpTo := by unfold meanUpTo; fun_prop

theorem mean_deriv (t) (ht : t ∈ Ioi (0:ℝ)) : HasDerivAt meanUpTo (survival t) t := by
  have hd := ((primitive_deriv t).const_mul (3/2:ℝ)).sub
    (((hasDerivAt_id' t).mul (F_deriv ht)).div_const 2)
  convert hd using 1
  · rfl
  · rw [survival,kernel_value ht]
    have h₀ : t ≠ 0 := (show 0 < t from ht).ne'
    field_simp
    ring

theorem mean_limit (z : ℝ) : Tendsto meanUpTo atTop (𝓝 (3/2 * theta z)) := by
  have h := ((primitive_limit z).const_mul (3/2:ℝ)).sub (boundary_limit.div_const 2)
  rw [zero_div,sub_zero] at h
  exact h

theorem mean_survival (z : ℝ) : IntegrableOn survival (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), survival t) = 3/2 * theta z := by
  have hn : ∀ x ∈ Ioi (0:ℝ), 0 ≤ survival x := fun x hx => survival_nn (le_of_lt hx)
  have hi := mean_cont.continuousWithinAt (x := 0) (s := Ici 0)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hi mean_deriv hn (mean_limit z),?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hi mean_deriv hn (mean_limit z)]
  simp [meanUpTo,primitive]

theorem decision_mean (z : ℝ) :
    (∫⁻ ω, decisionAt z ω ∂storm) = ENNReal.ofReal (3/2 * theta z) := by
  have he : decisionAt z =ᵐ[storm] fun ω => ENNReal.ofReal (decisionAt z ω).toReal :=
    (decision_finite z).mono fun _ h => (ENNReal.ofReal_toReal h.ne).symm
  obtain ⟨hi,hu⟩ := mean_survival z
  rw [lintegral_congr_ae he,lintegral_eq_lintegral_meas_lt storm
    (f := fun ω => (decisionAt z ω).toReal) (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      (decision_meas z).ennreal_toReal.aemeasurable,
    ← hu,ofReal_integral_eq_lintegral_ofReal hi (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact survival_nn (le_of_lt ht))]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 ≤ t := le_of_lt ht
  rw [survival,← decision_tail z ht',measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply measure_congr
  filter_upwards [decision_finite z] with ω hh
  exact propext (ENNReal.ofReal_lt_iff_lt_toReal ht' hh.ne).symm

theorem first_meeting (z : ℝ) :
    ∀ᵐ ω ∂storm, IsLeast
      {t : ℝ | 0 ≤ t ∧ (lower z (raw (Pocket.arrivals t ω)) ↔ upper z (raw (Pocket.arrivals t ω)))}
      (decisionAt z ω).toReal := by
  filter_upwards [decision_rule z,decision_finite z] with ω h hh
  refine ⟨⟨ENNReal.toReal_nonneg,(h _ ENNReal.toReal_nonneg).2.mp ?_⟩,fun t ht => ?_⟩
  · rw [ENNReal.ofReal_toReal hh.ne]
  · exact (ENNReal.le_ofReal_iff_toReal_le hh.ne ht.1).mp ((h _ ht.1).2.mpr ht.2)

end RsaFormal.ForceFront.Rods
