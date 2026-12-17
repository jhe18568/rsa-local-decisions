import SoftShelteringPoissonRain.Fluctuation.Area.Square

/-! # Exact tent integrals on rectangular quadrature cells -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

variable {a b L : ℝ}

theorem abs_primitive (b : ℝ) : (∫ x in (0:ℝ)..b, |x|) = b*|b|/2 := by
  rcases le_total 0 b with hb|hb
  · rw [abs_of_nonneg hb,intervalIntegral.integral_of_le hb]
    have he : (∫ x in Ioc (0:ℝ) b, |x|) = ∫ x in Ioc (0:ℝ) b, x :=
      setIntegral_congr_fun measurableSet_Ioc fun _ h => abs_of_pos h.1
    rw [he,← intervalIntegral.integral_of_le hb,integral_id]
    ring
  · rw [abs_of_nonpos hb,intervalIntegral.integral_symm,intervalIntegral.integral_of_le hb]
    have he : (∫ x in Ioc b (0:ℝ), |x|) = ∫ x in Ioc b (0:ℝ), -x :=
      setIntegral_congr_fun measurableSet_Ioc fun _ h => abs_of_nonpos h.2
    rw [he,integral_neg,← intervalIntegral.integral_of_le hb,integral_id]
    ring

theorem abs_integral (h : a ≤ b) :
    (∫ x in Icc a b, |x|) = (b*|b|-a*|a|)/2 := by
  have hc : Continuous fun x : ℝ => |x| := continuous_id.abs
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 a) (hc.intervalIntegrable a b)
  rw [abs_primitive,abs_primitive,intervalIntegral.integral_of_le h] at he
  rw [integral_Icc_eq_integral_Ioc]
  linarith only [he]

def tentPrice (L a b : ℝ) :=
  let l := max a (-L)
  let r := min b L
  if l ≤ r then r-l - (r*|r|-l*|l|)/2/L else 0

theorem tent_price (hL : 0 < L) (a b : ℝ) :
    (∫ h in Icc a b, tent L h) = tentPrice L a b := by
  have he : tent L = (Icc (-L) L).indicator (fun h => 1-|h|/L) := by
    ext h
    by_cases hi : h ∈ Icc (-L) L
    · rw [indicator_of_mem hi,tent,max_eq_left
        (sub_nonneg.mpr ((div_le_one hL).mpr (abs_le.mpr hi)))]
    · have hh : L < |h| := lt_of_not_ge fun he => hi (abs_le.mp he)
      rw [indicator_of_notMem hi,tent,max_eq_right
        (sub_nonpos.mpr ((one_le_div hL).mpr hh.le))]
  rw [he,setIntegral_indicator measurableSet_Icc,Icc_inter_Icc]
  simp only [tentPrice]
  split
  next h =>
    have hi : Continuous (fun x : ℝ => |x|/L) := by fun_prop
    rw [integral_sub (integrableOn_const isCompact_Icc.measure_lt_top.ne)
      hi.continuousOn.integrableOn_Icc,setIntegral_const,smul_eq_mul,mul_one,integral_div,
      abs_integral h,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr h)]
  next h => rw [Icc_eq_empty_of_lt (lt_of_not_ge h),setIntegral_empty]

theorem rectangle_price (z : Point) (hL : 0 < L) (a b c d : ℝ) :
    (∫ h in Icc a b ×ˢ Icc c d, alpha (Grid.square z L) h) =
      tentPrice L a b * tentPrice L c d := by
  simp_rw [square_alpha z _ hL]
  rw [Measure.volume_eq_prod,setIntegral_prod_mul (tent L) (tent L),tent_price hL,tent_price hL]

end RsaFormal.ForceFront.Fluctuation
