import SoftShelteringPoissonRain.Fluctuation.FiniteTime.Shift

/-! # Convolution on the free gaps, including the final charged interval -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Clock

open Real
abbrev Seq := ℕ → ℝ

/-- k is the number of label clocks still ahead. Column zero is the
remaining part after the last label. -/
def scalar (r : Seq) : ℕ → ℝ → ℝ
  | 0,t => exp (-(r 0 * t))
  | k+1,t => exp (-(r (k+1)*t)) *
      ∫ s in (0:ℝ)..t, exp (r (k+1)*s) * scalar r k s

theorem scalar_conv (r : Seq) (k) (t : ℝ) :
    scalar r (k+1) t = ∫ s in (0:ℝ)..t, exp (-(r (k+1)*s))*scalar r k (t-s) := by
  have he := intervalIntegral.integral_comp_sub_left
    (a := (0:ℝ)) (b := t) (fun s => exp (r (k+1)*s)*scalar r k s) t
  rw [sub_self,sub_zero] at he
  rw [scalar,← he,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [← mul_assoc,← exp_add,show -(r (k+1)*t)+r (k+1)*(t-x) = -(r (k+1)*x) by ring]

theorem scalar_zero (r : Seq) (k) : scalar r k 0 = if k = 0 then 1 else 0 := by
  cases k <;> simp [scalar]

theorem scalar_deriv (r : Seq) (k : ℕ) (t : ℝ) :
    HasDerivAt (scalar r k)
      ((if k = 0 then 0 else scalar r (k-1) t) - r k * scalar r k t) t := by
  induction k generalizing t with
  | zero =>
    have hd := (((hasDerivAt_id' t).const_mul (r 0)).neg).exp
    rw [show scalar r 0 = (fun s => exp (-(r 0*s))) from funext fun _ => scalar.eq_1 _ _]
    convert hd using 1
    simp; ring
  | succ k ih =>
    have hc : Continuous (scalar r k) := continuous_iff_continuousAt.mpr fun t => (ih t).continuousAt
    have h : Continuous fun s => exp (r (k+1)*s)*scalar r k s := by fun_prop
    have hi := intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable (a := 0) (b := t))
      h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
    have hd := (((hasDerivAt_id' t).const_mul (r (k+1))).neg).exp
    rw [show scalar r (k+1) = (fun t => exp (-(r (k+1)*t)) *
      ∫ s in (0:ℝ)..t, exp (r (k+1)*s)*scalar r k s) from funext fun _ => scalar.eq_2 _ _ _]
    convert hd.fun_mul hi using 1
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,Pi.neg_apply,mul_one]
    rw [← mul_assoc _ (exp (r (k+1)*t)),← exp_add,neg_add_cancel,exp_zero]
    ring

theorem scalar_unique {f g b : ℝ → ℝ} {a : ℝ}
    (hf : ∀ x, HasDerivAt f (b x - a*f x) x)
    (hg : ∀ x, HasDerivAt g (b x - a*g x) x) (h : f 0 = g 0) : f = g := by
  let k := fun x => exp (a*x)*(f x-g x)
  have hk (x) : HasDerivAt k 0 x := by
    convert (((hasDerivAt_id' x).const_mul a).exp).fun_mul ((hf x).sub (hg x)) using 1
    simp only [Pi.sub_apply]; ring
  funext t
  have he := is_const_of_deriv_eq_zero (fun t => (hk t).differentiableAt)
    (fun x => (hk x).deriv) t 0
  simpa [k,h,(exp_pos _).ne',sub_eq_zero] using he

end Clock

end RsaFormal.ForceFront.Fluctuation
