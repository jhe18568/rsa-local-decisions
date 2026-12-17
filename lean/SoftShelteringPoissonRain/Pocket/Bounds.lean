import SoftShelteringPoissonRain.Pocket.Mixture

/-! # Explicit positive constants for the inverse square-root and inverse time tails -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {t T H : ℝ}

def cutSize (T : ℝ) := 1/(48*√T)

theorem cut_bounds (hT : 1 ≤ T) : cutSize T ∈ Ioc 0 (1/48) := by
  have h : 1 ≤ √T := by simpa using sqrt_le_sqrt hT
  rw [cutSize]
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem cut_kernel (ht : 0 < t) (hT : 1 ≤ T) {s} (hs : s ∈ Ioo 0 (cutSize T)) :
    ENNReal.ofReal (exp (-1)) ≤ kernel t T s := by
  have hp : 0 < T := zero_lt_one.trans_le hT
  have he : (cutSize T)^2 * T = 1/48^2 := by
    rw [cutSize,div_pow,mul_pow,sq_sqrt hp.le]
    field_simp
  have hh : 36*π*s^2*(T-t) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left (sub_le_self T ht.le) (show 0 ≤ 36*π*s^2 by positivity)).trans
    have h := mul_le_mul_of_nonneg_right (sq_le_sq₀ hs.1.le (cut_bounds hT).1.le |>.mpr hs.2.le) hp.le
    rw [he] at h
    nlinarith [mul_le_mul_of_nonneg_left h pi_pos.le,pi_lt_four]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (neg_le_neg hh))

def factor (cross : Bool) := if cross then π/4 else π/64
def power (cross : Bool) : ℕ := if cross then 2 else 1

theorem factor_pos (cross) : 0 < factor cross := by cases cross <;> simp [factor] <;> positivity

theorem weight_integral (cross : Bool) (hh : 0 < H) :
    (∫⁻ s in Ioo 0 H, ENNReal.ofReal (weight cross s)) =
      ENNReal.ofReal (factor cross * H ^ power cross) := by
  cases cross
  · simp only [weight,factor,power,Bool.false_eq_true,ite_false,setLIntegral_const,volume_Ioo,sub_zero,
      pow_one,ENNReal.ofReal_mul (by positivity : 0 ≤ π/64)]
  · simp only [weight,factor,power,ite_true]
    have hc : Continuous (fun s : ℝ => π*s/2) := by fun_prop
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self),
      ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hh.le,
      intervalIntegral.integral_div,intervalIntegral.integral_const_mul,integral_id]
    · congr 1; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact div_nonneg (mul_nonneg pi_pos.le hs.1.le) (by norm_num)

def constant (t : ℝ) (cross : Bool) :=
  (prefactor t).toReal * exp (-1) * factor cross / 48 ^ power cross

theorem constant_pos (ht : 0 < t) (cross) : 0 < constant t cross :=
  div_pos (mul_pos (mul_pos (ENNReal.toReal_pos (prefactor_pos ht).ne'
    (prefactor_fin t)) (exp_pos _)) (factor_pos _)) (by positivity)

theorem power_tail (z : Point) (cross : Bool) (ht : 0 < t) (hT : t ≤ T) (hh : 1 ≤ T) :
    constant t cross / (√T)^power cross ≤ (law plane).real (outcome z t T cross) := by
  have hc := cut_bounds hh
  have hm := mixture z cross ht hT hc.2
  have he := le_trans (mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo
    (f := fun s => ENNReal.ofReal (exp (-1)) * ENNReal.ofReal (weight cross s))
    (fun s hs => mul_le_mul_left (cut_kernel ht hh hs) _)) _) hm
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,weight_integral cross hc.1] at he
  have h := ENNReal.toReal_mono (measure_ne_top _ _) he
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le,
    ENNReal.toReal_ofReal (mul_nonneg (factor_pos cross).le (pow_nonneg hc.1.le _))] at h
  refine le_trans (le_of_eq ?_) h
  unfold constant cutSize
  rw [div_pow,one_pow,mul_pow]
  ring

theorem guaranteed_tail (z : Point) (ht : 0 < t) (hT : t ≤ T) (hh : 1 ≤ T) :
    constant t false / √T ≤ (law plane).real (joint z t T) := by
  have h := power_tail z false ht hT hh
  rw [measureReal_def,result_false z t (ht.le.trans hT),power] at h
  simpa only [Bool.false_eq_true,ite_false,pow_one,measureReal_def] using h

theorem pending_tail (z : Point) (ht : 0 < t) (hT : t ≤ T) (hh : 1 ≤ T) :
    constant t true / T ≤ (law plane).real (pending z T) := by
  have h := power_tail z true ht hT hh
  rw [measureReal_def,result_true,power,ite_eq_left rfl,sq_sqrt (ht.le.trans hT)] at h
  exact h

end RsaFormal.ForceFront.Pocket
