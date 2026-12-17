import SoftShelteringPoissonRain.Pocket.ProtectedMass

/-! # Exact evaluation of the aperture integral with a moving circumcenter -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {u t T H : ℝ}

/-- Before multiplying by the annulus coefficient π/2. -/
def band (u H : ℝ) := ∫ s in (0:ℝ)..H, s * gaussian u s

theorem band_zero (H : ℝ) : band 0 H = H^2/2 := by
  simp [band,gaussian,integral_id]

theorem band_value (hu : 0 < u) (H : ℝ) :
    band u H = (1-exp (-(36*π*H^2*u))) / (72*π*u) := by
  let f := fun s : ℝ => (1-gaussian u s) / (72*π*u)
  have hd (s : ℝ) : HasDerivAt f (s * gaussian u s) s := by
    have hg : HasDerivAt (gaussian u) (gaussian u s * (-(36*π*(2*s)*u))) s := by
      have hh := (((((hasDerivAt_id' s).pow 2).const_mul (36*π)).mul_const u).neg).exp
      norm_num at hh
      rw [mul_neg]
      exact hh
    refine ((hg.const_sub 1).div_const _).congr_deriv ?_
    field_simp
    ring
  have hc : Continuous (fun s : ℝ => s * gaussian u s) := by
    unfold gaussian
    fun_prop
  rw [band,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable _ _)]
  simp [f,gaussian]

theorem band_nonneg (u : ℝ) (hh : 0 ≤ H) : 0 ≤ band u H :=
  intervalIntegral.integral_nonneg hh fun _ hs => mul_nonneg hs.1 (exp_pos _).le

theorem weighted_band (t T : ℝ) (hh : 0 ≤ H) :
    (∫⁻ s in Ioo 0 H, kernel t T s * ENNReal.ofReal (weight true s)) =
      ENNReal.ofReal (π/2 * band (T-t) H) := by
  have hc : Continuous (fun s : ℝ => π/2 * (s * gaussian (T-t) s)) := by
    unfold gaussian
    fun_prop
  rw [band,← intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hh,
    integral_Ioc_eq_integral_Ioo,ofReal_integral_eq_lintegral_ofReal
      (hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
  · apply lintegral_congr
    intro s
    change ENNReal.ofReal (gaussian (T-t) s) * ENNReal.ofReal (π*s/2) = _
    rw [← ENNReal.ofReal_mul (show 0 ≤ gaussian (T-t) s from (exp_pos _).le)]
    congr 1
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact mul_nonneg (by positivity) (mul_nonneg hs.1.le (exp_pos _).le)

theorem family_mixture (z : Point) (cross : Bool) (ht : 0 < t) (hT : t ≤ T) :
    (jacobianFactor t).toReal * (π/2 * band (T-t) (1/48)) ≤
      (law plane).real (longWait z cross t T) := by
  have hw (s : ℝ) (hs : s ∈ Ioo 0 (1/48:ℝ)) : weight true s ≤ weight cross s := by
    cases cross
    · change π*s/2 ≤ π/64
      nlinarith [mul_le_mul_of_nonneg_left hs.2.le pi_pos.le,pi_pos]
    · exact le_rfl
  have h := le_trans (mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo
    (f := fun s => kernel t T s * ENNReal.ofReal (weight true s)) (fun s hs =>
      mul_le_mul_right (ENNReal.ofReal_le_ofReal (hw s hs)) _)) _)
    (protected_mixture z cross ht hT le_rfl)
  rw [weighted_band t T (by norm_num)] at h
  have he := ENNReal.toReal_mono (measure_ne_top _ _) h
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_nonneg (by positivity)
    (band_nonneg _ (by norm_num)))] at he

theorem band_mixture (z : Point) (ht : 0 < t) (hT : t ≤ T) :
    (jacobianFactor t).toReal * (π/2 * band (T-t) (1/48)) ≤
      (law plane).real (longWait z true t T) :=
  family_mixture z true ht hT

theorem band_delay (hu : 0 < u) :
    π/2 * band u (1/48) = (1-exp (-(π*u/64))) / (144*u) := by
  rw [band_value hu,show 36*π*(1/48:ℝ)^2*u = π*u/64 by ring]
  field_simp
  ring

end RsaFormal.ForceFront.Pocket
