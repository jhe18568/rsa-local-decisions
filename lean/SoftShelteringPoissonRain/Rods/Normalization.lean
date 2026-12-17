import SoftShelteringPoissonRain.Rods.Ode
import SoftShelteringExtensions.Endpoint

/-! # Normalizing the hierarchy and reusing the Rényi kernel -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

open SoftSheltering.Extensions
variable {a b t : ℝ}

def F (t : ℝ) := exp (-2*stripRenyiD t)

def kernel (t : ℝ) := ∫ u in (0:ℝ)..1, exp (-(u*t))

theorem kernel_value (ht : 0 < t) : kernel t = (1-exp (-t))/t := by
  have he (u : ℝ) : -(u*t) = (-t)*u := by ring
  unfold kernel
  simp_rw [he]
  rw [intervalIntegral.integral_comp_mul_left exp (neg_ne_zero.mpr ht.ne'),integral_exp,
    mul_zero,mul_one,exp_zero,smul_eq_mul]
  ring

@[fun_prop] theorem F_cont : Continuous F :=
  (continuous_const.mul stripRenyiD_continuous).rexp

@[simp] theorem F_zero : F 0 = 1 := by simp [F,stripRenyiD]

theorem F_pos (t) : 0 < F t := exp_pos _

theorem F_le (ht : 0 ≤ t) : F t ≤ 1 := by
  have hh := stripD_mono (s := 0) le_rfl ht
  have he : stripRenyiD 0 = 0 := by simp [stripRenyiD]
  exact exp_le_one_iff.mpr (by linarith)

theorem F_deriv (ht : 0 < t) :
    HasDerivAt F (-2*kernel t*F t) t := by
  have he : HasDerivAt stripRenyiD ((1-exp (-t))/t) t := by
    apply intervalIntegral.integral_hasDerivAt_right (stripDInterval _ _)
    · exact (by fun_prop : Measurable (fun x : ℝ => (1-exp (-x))/x)).stronglyMeasurable.stronglyMeasurableAtFilter
    · exact (continuousAt_const.sub (continuousAt_id.neg.rexp)).div continuousAt_id ht.ne'
  rw [kernel_value ht]
  convert (he.const_mul (-2)).exp using 1
  · rfl
  · unfold F; ring

/-- A normalized empty-window probability. The end effects now have
total rate at most two independently of the window length. -/
def normQ (a b t : ℝ) := exp ((b-a-2)*t) * Q a b t

def ends (a b t : ℝ) :=
  (∫ u in (0:ℝ)..1, Q (a-u) b t) + ∫ u in (0:ℝ)..1, Q a (b+u) t

@[simp] theorem normQ_zero (a b) : normQ a b 0 = 1 := by simp [normQ,Q_zero]

@[fun_prop] theorem normQ_cont (a b) : Continuous (normQ a b) :=
  (continuous_const.mul continuous_id).rexp.mul (Q_cont _ _)

theorem ends_nn (a b t) : 0 ≤ ends a b t :=
  add_nonneg (intervalIntegral.integral_nonneg zero_le_one fun _ _ => (Q_bounds _ _ _).1)
    (intervalIntegral.integral_nonneg zero_le_one fun _ _ => (Q_bounds _ _ _).1)

theorem normQ_deriv (hab : a+2 ≤ b) (ht : 0 < t) :
    HasDerivAt (normQ a b) (-(exp ((b-a-2)*t)*ends a b t)) t := by
  have h := (((hasDerivAt_id' t).const_mul (b-a-2)).exp).mul (Q_deriv a b ht)
  convert h using 1
  · rfl
  · rw [hierarchy hab,ends]
    ring

theorem falls {f f' : ℝ → ℝ} (hf : Continuous f)
    (hd : ∀ t, 0 < t → HasDerivAt f (f' t) t) (hs : ∀ t, 0 < t → f' t ≤ 0) :
    AntitoneOn f (Ici 0) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Ici _) hf.continuousOn
  · rw [interior_Ici]
    exact fun t ht => (hd t ht).hasDerivWithinAt
  · rw [interior_Ici]
    exact hs

theorem normQ_bounds (hab : a+2 ≤ b) (ht : 0 ≤ t) : normQ a b t ∈ Icc (0:ℝ) 1 := by
  have he := falls (normQ_cont a b) (fun _ hh => normQ_deriv hab hh)
    (fun _ _ => neg_nonpos.mpr (mul_nonneg (exp_pos _).le (ends_nn _ _ _)))
  exact ⟨mul_nonneg (exp_pos _).le (Q_bounds _ _ _).1,
    (he (le_refl (0:ℝ)) ht ht).trans_eq (normQ_zero _ _)⟩

end RsaFormal.ForceFront.Rods
