import SoftShelteringPoissonRain.Rods.HalfODE

/-! # Two normalizations of the decision tail from the actual gaps and from two half-line processes -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real


open scoped Topology
variable {t : ℝ}

theorem short_integral (ht : 0 < t) :
    (∫ u in (0:ℝ)..1, 2*u*exp (-(u*t))) = 2*(1-(1+t)*exp (-t))/t^2 := by
  let f := fun u => -2*(1+u*t)*exp (-(u*t))/t^2
  have hd (u : ℝ) : HasDerivAt f (2*u*exp (-(u*t))) u := by
    have h := (hasDerivAt_id' u).mul_const t
    have hh := ((((h.const_add 1).const_mul (-2)).fun_mul h.neg.exp).div_const (t^2))
    convert hh using 1
    simp only [Pi.neg_apply]
    field_simp
    ring
  have hc : Continuous (fun u : ℝ => 2*u*exp (-(u*t))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable _ _)]
  simp only [f,one_mul,zero_mul,neg_zero,exp_zero]
  ring

def linearPrimitive (a t u : ℝ) := -((a+u)*t+1)*exp (-(u*t))/t^2

theorem linear_deriv (ht : 0 < t) (a u : ℝ) :
    HasDerivAt (linearPrimitive a t) ((a+u)*exp (-(u*t))) u := by
  have h := hasDerivAt_id' u
  have hd := ((((h.const_add a).mul_const t).add_const 1).neg.fun_mul
    (h.mul_const t).neg.exp).div_const (t^2)
  unfold linearPrimitive
  convert hd using 1
  simp only [Pi.neg_apply]
  field_simp
  ring

theorem linear_limit (ht : 0 < t) (a) : Tendsto (linearPrimitive a t) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun u => u*exp (-(u*t))) atTop (𝓝 0) := by
    simpa only [rpow_one,neg_mul,mul_comm t] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 t ht
  have h₂ : Tendsto (fun u => exp (-(u*t))) atTop (𝓝 0) := by
    simpa only [rpow_zero,one_mul,neg_mul,mul_comm t] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 t ht
  have he := (((h₁.mul_const t).add (h₂.const_mul (a*t+1))).neg).div_const (t^2)
  simp only [zero_mul,mul_zero,add_zero,neg_zero,zero_div] at he
  refine he.congr fun u => ?_
  unfold linearPrimitive
  ring

theorem linear_integral (ht : 0 < t) {a b : ℝ} (h : 0 ≤ a+b) :
    (∫ u in Ioi b, (a+u)*exp (-(u*t))) = ((a+b)*t+1)*exp (-(b*t))/t^2 := by
  have hc := (linear_deriv ht a b).continuousAt.continuousWithinAt (s := Ici b)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc (fun u _ => linear_deriv ht a u)
    (fun u hu => mul_nonneg (by linarith [show b < u from hu]) (exp_pos _).le)
    (linear_limit ht a)]
  unfold linearPrimitive
  ring

theorem gap_success_rate (ht : 0 < t) :
    t^2*F t * (∫ u in Ioi (0:ℝ), u*exp (-(u*t))) = F t := by
  have he := linear_integral ht (a := 0) (b := 0) (by norm_num)
  simp only [zero_add,zero_mul,add_zero,neg_zero,exp_zero,one_mul] at he
  rw [he]
  field_simp

theorem long_integral (ht : 0 < t) :
    (∫ u in Ioi (1:ℝ), (1+u)*exp (-(u*t))) = (2*t+1)*exp (-t)/t^2 := by
  rw [linear_integral ht (by norm_num),one_mul,one_add_one_eq_two]

theorem evaluate_gap (ht : 0 < t) :
    t^2*F t * ((∫ u in (0:ℝ)..1, 2*u*exp (-(u*t))) +
        ∫ u in Ioi (1:ℝ), (1+u)*exp (-(u*t))) = (2-exp (-t))*F t := by
  rw [short_integral ht,long_integral ht]
  field_simp
  ring

/-- No use of the union of the two windows, or of its probability. -/
theorem tail_by_gaps (z : ℝ) (ht : 0 < t) :
    storm.real {ω | ENNReal.ofReal t < decisionAt z ω} = (2-exp (-t))*F t :=
  (decision_integrals z ht).trans (evaluate_gap ht)

/-- No use of the gap density or of the full-line hierarchy. -/
theorem tail_by_halves (z : ℝ) (ht : 0 ≤ t) :
    storm.real {ω | ENNReal.ofReal t < decisionAt z ω} = (2-exp (-t))*F t := by
  rw [measureReal_congr (two_windows z t ht)]
  have hm := measureReal_union_add_inter (μ := storm) (s := emptyAt (z-2) z t)
    (empty_meas (z-1) (z+1) t)
  rw [overlap (by linarith) (by linarith) (by linarith)] at hm
  have he₁ := half_void_law (a := z-2) (b := z) (by linarith) ht
  have he₂ := half_void_law (a := z-1) (b := z+1) (by linarith) ht
  have he₃ := half_void_law (a := z-2) (b := z+1) (by linarith) ht
  rw [show z-(z-2)-2 = 0 by ring,zero_mul,neg_zero,exp_zero,one_mul] at he₁
  rw [show z+1-(z-1)-2 = 0 by ring,zero_mul,neg_zero,exp_zero,one_mul] at he₂
  rw [show z+1-(z-2)-2 = 1 by ring,one_mul] at he₃
  unfold Q at *
  linarith only [he₁,he₂,he₃,hm]

end RsaFormal.ForceFront.Rods
