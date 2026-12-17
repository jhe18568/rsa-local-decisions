/-
Copyright (c) 2026 PHY4217 ZG01 RSA FYP.
-/

import SingleOrientationAndHoleBarrier
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Topology.Connected.PathConnected

noncomputable section

open Set MeasureTheory Topology Filter
open scoped Real ENNReal

namespace RsaFormal

/-- Any monic quadratic `t ↦ t² + b t + d` attains its maximum on `[a, c]` at an endpoint. -/
theorem quad_1d_le_endpoints {a c b d t : ℝ} (ha : a ≤ t) (hc : t ≤ c) :
    t ^ 2 + b * t + d ≤ max (a ^ 2 + b * a + d) (c ^ 2 + b * c + d) := by
  by_cases heq : a = c
  · have ht : t = a := le_antisymm (hc.trans heq.symm.le) ha
    subst ht; exact le_max_left _ _
  · have hac : 0 < c - a := sub_pos.mpr (lt_of_le_of_ne (ha.trans hc) heq)
    set M := max (a ^ 2 + b * a + d) (c ^ 2 + b * c + d)
    have hMa : a ^ 2 + b * a + d ≤ M := le_max_left _ _
    have hMc : c ^ 2 + b * c + d ≤ M := le_max_right _ _
    have hid : (c - a) * (t ^ 2 + b * t + d) =
        (c - t) * (a ^ 2 + b * a + d) + (t - a) * (c ^ 2 + b * c + d) -
        (c - a) * (t - a) * (c - t) := by ring
    have hrem : 0 ≤ (c - a) * (t - a) * (c - t) := by
      have h1 : 0 ≤ t - a := sub_nonneg.mpr ha
      have h2 : 0 ≤ c - t := sub_nonneg.mpr hc
      positivity
    have hbound : (c - a) * (t ^ 2 + b * t + d) ≤ (c - a) * M := by
      have h1 : (c - t) * (a ^ 2 + b * a + d) ≤ (c - t) * M :=
        mul_le_mul_of_nonneg_left hMa (sub_nonneg.mpr hc)
      have h2 : (t - a) * (c ^ 2 + b * c + d) ≤ (t - a) * M :=
        mul_le_mul_of_nonneg_left hMc (sub_nonneg.mpr ha)
      linarith
    nlinarith

/-- **4-Corner Maximum Theorem** for the distance-squared quadratic
`Q(r_q, r_j) = r_q² + r_j² - 2 c r_q r_j` on the closed rectangle `[a₁, b₁] × [a₂, b₂]`. -/
theorem quad_dist_le_four_corners {a₁ b₁ a₂ b₂ c r_q r_j : ℝ}
    (hrq1 : a₁ ≤ r_q) (hrq2 : r_q ≤ b₁) (hrj1 : a₂ ≤ r_j) (hrj2 : r_j ≤ b₂) :
    r_q ^ 2 + r_j ^ 2 - 2 * c * r_q * r_j ≤
      max (max (a₁ ^ 2 + a₂ ^ 2 - 2 * c * a₁ * a₂) (a₁ ^ 2 + b₂ ^ 2 - 2 * c * a₁ * b₂))
          (max (b₁ ^ 2 + a₂ ^ 2 - 2 * c * b₁ * a₂) (b₁ ^ 2 + b₂ ^ 2 - 2 * c * b₁ * b₂)) := by
  have h1 : r_q ^ 2 + r_j ^ 2 - 2 * c * r_q * r_j ≤
      max (a₁ ^ 2 + r_j ^ 2 - 2 * c * a₁ * r_j) (b₁ ^ 2 + r_j ^ 2 - 2 * c * b₁ * r_j) := by
    have hq := quad_1d_le_endpoints (b := -(2 * c * r_j)) (d := r_j ^ 2) hrq1 hrq2
    convert hq using 1 <;> [ring; (congr 1 <;> ring)]
  have ha : a₁ ^ 2 + r_j ^ 2 - 2 * c * a₁ * r_j ≤
      max (a₁ ^ 2 + a₂ ^ 2 - 2 * c * a₁ * a₂) (a₁ ^ 2 + b₂ ^ 2 - 2 * c * a₁ * b₂) := by
    have hq := quad_1d_le_endpoints (b := -(2 * c * a₁)) (d := a₁ ^ 2) hrj1 hrj2
    convert hq using 1 <;> [ring; (congr 1 <;> ring)]
  have hb : b₁ ^ 2 + r_j ^ 2 - 2 * c * b₁ * r_j ≤
      max (b₁ ^ 2 + a₂ ^ 2 - 2 * c * b₁ * a₂) (b₁ ^ 2 + b₂ ^ 2 - 2 * c * b₁ * b₂) := by
    have hq := quad_1d_le_endpoints (b := -(2 * c * b₁)) (d := b₁ ^ 2) hrj1 hrj2
    convert hq using 1 <;> [ring; (congr 1 <;> ring)]
  exact h1.trans (max_le_max ha hb)

/-- **Divergence of the `k / √t` tail Lebesgue integral on `[1, ∞)`**:
for any `k > 0`, `∫⁻ t in [1, ∞), ENNReal.ofReal (k / √t) = ⊤`. -/
theorem lintegral_inv_sqrt_Ici_eq_top {k : ℝ} (hk : 0 < k) :
    ∫⁻ t in Set.Ici (1 : ℝ), ENNReal.ofReal (k / Real.sqrt t) = ⊤ := by
  by_contra h
  have hi : IntegrableOn (fun t => k / Real.sqrt t) (Ici 1) volume :=
    ⟨(measurable_const.div Real.continuous_sqrt.measurable).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal
      (.of_forall fun _ => div_nonneg hk.le (Real.sqrt_nonneg _))).mpr (lt_top_iff_ne_top.mpr h)⟩
  apply not_integrableOn_Ioi_rpow_of_neg_one_le (a := 1) (s := -(1/2)) (by norm_num)
  refine IntegrableOn.congr_fun ((hi.mono_set Ioi_subset_Ici_self).div_const k) ?_ measurableSet_Ioi
  intro x hx
  dsimp only
  rw [Real.rpow_neg (show 0 < x from zero_lt_one.trans hx).le, ← Real.sqrt_eq_rpow]
  field_simp

/-- The comparison step is independent of the codomain of the random time.
In particular, no finiteness assumption on that time is needed. -/
theorem lintegral_tail_of_inv_sqrt {S : ℝ → ℝ≥0∞} {k : ℝ} (hk : 0 < k)
    (hS : ∀ t : ℝ, 1 ≤ t → ENNReal.ofReal (k / Real.sqrt t) ≤ S t) :
    (∫⁻ t in Ici (1 : ℝ), S t) = ⊤ ∧ (∫⁻ t in Ioi (0 : ℝ), S t) = ⊤ := by
  have h : (∫⁻ t in Ici (1 : ℝ), S t) = ⊤ := by
    rw [eq_top_iff, ← lintegral_inv_sqrt_Ici_eq_top hk]
    exact setLIntegral_mono' measurableSet_Ici fun t ht => hS t ht
  refine ⟨h, ?_⟩
  rw [eq_top_iff, ← h]
  exact lintegral_mono_set (Ici_subset_Ioi.mpr zero_lt_one)

/-- **Infinite Expected Saturation Time (Genuine Layer-Cake Theorem)**:
on ANY measure space `(Ω, μ)`, if a nonnegative measurable random variable `T : Ω → ℝ`
has tail probability `μ {ω | t < T ω} ≥ k / √t` for all `t ≥ 1` (`k > 0`),
then its Lebesgue expectation diverges: `∫⁻ ω, ENNReal.ofReal (T ω) ∂μ = ⊤`. -/
theorem expected_saturation_time_eq_top {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {T : Ω → ℝ} (hT_nn : 0 ≤ᵐ[μ] T) (hT_meas : AEMeasurable T μ)
    {k : ℝ} (hk : 0 < k)
    (htail : ∀ t : ℝ, 1 ≤ t → ENNReal.ofReal (k / Real.sqrt t) ≤ μ {ω | t < T ω}) :
    ∫⁻ ω, ENNReal.ofReal (T ω) ∂μ = ⊤ := by
  rw [MeasureTheory.lintegral_eq_lintegral_meas_lt μ hT_nn hT_meas]
  exact (lintegral_tail_of_inv_sqrt (S := fun t => μ {ω | t < T ω}) hk htail).2

end RsaFormal
