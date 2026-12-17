import SoftShelteringPoissonRain.Rods.Normalization

/-! # Uniqueness by a uniform factorial bound, with both boundary extensions unbounded -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

open scoped Topology
variable {a b t : ℝ}

def err (n : ℕ) (t : ℝ) := (2*t)^n / n.factorial

theorem err_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (err (n+1)) (2*err n t) t := by
  have h := (((hasDerivAt_id' t).const_mul 2).fun_pow (n+1)).div_const ((n+1).factorial:ℝ)
  unfold err
  convert h using 1
  rw [Nat.factorial_succ,Nat.add_sub_cancel]
  push_cast
  field_simp

theorem end_estimate {f : ℝ → ℝ} {c M : ℝ} (ht : 0 ≤ t)
    (hi : IntervalIntegrable f volume 0 1)
    (he : ∀ u ∈ Icc (0:ℝ) 1, |exp ((c+u)*t) * f u - F t| ≤ M) :
    |exp (c*t) * (∫ u in (0:ℝ)..1, f u) - kernel t * F t| ≤ M := by
  let g := fun u => exp (-(u*t)) * F t
  have hg : Continuous g := by unfold g; fun_prop
  have hh : ∀ u ∈ uIoc (0:ℝ) 1, ‖exp (c*t)*f u - g u‖ ≤ M := by
    intro u hu
    rw [uIoc_of_le zero_le_one] at hu
    have hh : exp (c*t)*f u - g u =
        exp (-(u*t)) * (exp ((c+u)*t)*f u - F t) := by
      unfold g
      rw [mul_sub,← mul_assoc,← exp_add,show -(u*t)+(c+u)*t = c*t by ring]
    rw [Real.norm_eq_abs,hh,abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hu.1.le ht)))).trans (he _ ⟨hu.1.le,hu.2⟩)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hh
  rw [Real.norm_eq_abs,intervalIntegral.integral_sub (hi.const_mul _) (hg.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,sub_zero,abs_one,mul_one] at h
  unfold g at h
  rw [intervalIntegral.integral_mul_const] at h
  exact h

theorem ends_bound (hab : a+2 ≤ b) (ht : 0 ≤ t) (n : ℕ)
    (ih : ∀ a b, a+2 ≤ b → |normQ a b t - F t| ≤ err n t) :
    |-(exp ((b-a-2)*t)*ends a b t) - -2*kernel t*F t| ≤ 2*err n t := by
  have hl := end_estimate (c := b-a-2) (f := fun u => Q (a-u) b t) (M := err n t) ht
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr (bounded_integral
      (Q_meas (measurable_const.sub measurable_id) measurable_const measurable_const)
      (fun _ => Q_bounds _ _ _))) (fun u hu => by
      rw [show b-a-2+u = b-(a-u)-2 by ring]
      exact ih _ _ (by linarith [hu.1]))
  have hr := end_estimate (c := b-a-2) (f := fun u => Q a (b+u) t) (M := err n t) ht
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr (bounded_integral
      (Q_meas measurable_const (measurable_const.add measurable_id) measurable_const)
      (fun _ => Q_bounds _ _ _))) (fun u hu => by
      rw [show b-a-2+u = b+u-a-2 by ring]
      exact ih _ _ (by linarith [hu.1]))
  rw [ends,abs_le]
  constructor <;> linarith only [abs_le.mp hl,abs_le.mp hr]

theorem factorial_bound (n : ℕ) (a b : ℝ) (hab : a+2 ≤ b) (t : ℝ) (ht : 0 ≤ t) :
    |normQ a b t-F t| ≤ err n t := by
  induction n generalizing a b t with
  | zero =>
    obtain ⟨h₁,h₂⟩ := normQ_bounds hab ht
    rw [err,abs_le]
    simp only [Nat.factorial_zero,Nat.cast_one,pow_zero,div_one]
    constructor <;> linarith [F_pos t,F_le ht]
  | succ n ih =>
    let f := fun s => normQ a b s-F s
    let g := fun s => -(exp ((b-a-2)*s)*ends a b s) - -2*kernel s*F s
    have hc : Continuous f := (normQ_cont _ _).sub F_cont
    have he : Continuous (err (n+1)) := by unfold err; fun_prop
    have hd (s) (hs : 0 < s) : HasDerivAt f (g s) s :=
      (normQ_deriv hab hs).sub (F_deriv hs)
    have hh (s) (hs : 0 < s) : |g s| ≤ 2*err n s :=
      ends_bound hab hs.le n (fun a b h => ih a b h s hs.le)
    have hl := falls (hc.sub he) (fun s hs => (hd s hs).sub (err_deriv n s))
      (fun s hs => sub_nonpos.mpr (abs_le.mp (hh s hs)).2)
    have hr := falls (hc.neg.sub he) (fun s hs => (hd s hs).neg.sub (err_deriv n s))
      (fun s hs => sub_nonpos.mpr (by linarith [(abs_le.mp (hh s hs)).1]))
    have h₀ : f 0 = 0 := by simp [f]
    have h₀' : err (n+1) 0 = 0 := by simp [err]
    have h₁ := hl (mem_Ici.mpr (le_refl (0:ℝ))) ht ht
    have h₂ := hr (mem_Ici.mpr (le_refl (0:ℝ))) ht ht
    simp only [Pi.sub_apply,Pi.neg_apply,h₀,h₀'] at h₁ h₂
    change |f t| ≤ _
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem void_law (hab : a+2 ≤ b) (ht : 0 ≤ t) :
    Q a b t = exp (-((b-a-2)*t)) * F t := by
  have he : |normQ a b t-F t| ≤ 0 :=
    ge_of_tendsto (summable_pow_div_factorial (2*t)).tendsto_atTop_zero
      (Eventually.of_forall fun n => factorial_bound n a b hab t ht)
  have hh := sub_eq_zero.mp (abs_nonpos_iff.mp he)
  rw [← hh,normQ,← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]

theorem width_two (a : ℝ) (ht : 0 ≤ t) : Q a (a+2) t = F t := by
  rw [void_law le_rfl ht,show (a+2-a-2) = 0 by ring,zero_mul,neg_zero,exp_zero,one_mul]

end RsaFormal.ForceFront.Rods
