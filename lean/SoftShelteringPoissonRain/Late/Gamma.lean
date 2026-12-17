import SoftShelteringPoissonRain.Late.Tiling

/-! # The envelope for a surviving legal subset of a clique -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Late
open Window Midpoint

open Real (exp log)

variable {v m t u : ℝ}

/-- Continuous on the whole line, used only at nonnegative times. -/
def γ (v t : ℝ) := v / max 1 (v*t) * exp (-(min (v*t) 1))

def H (v u : ℝ) := ∫ t in (0:ℝ)..u, γ v t

theorem gamma_cont (v : ℝ) : Continuous (γ v) := by
  unfold γ
  exact (continuous_const.div (continuous_const.max (continuous_const.mul continuous_id'))
    (fun _ => (zero_lt_one.trans_le (le_max_left _ _)).ne')).mul (by fun_prop)

theorem gamma_early (h : v*t ≤ 1) : γ v t = v * exp (-(v*t)) := by
  simp [γ,max_eq_left h,min_eq_left h]

theorem gamma_late (h : 1 ≤ v*t) (hv : 0 < v) : γ v t = 1 / (exp 1 * t) := by
  have ht : 0 < t := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one h) hv.le
  rw [γ,max_eq_right h,min_eq_right h,Real.exp_neg]
  field_simp

theorem gamma_nn (hv : 0 ≤ v) (t : ℝ) : 0 ≤ γ v t := by
  unfold γ
  positivity

theorem gamma_le (hv : 0 ≤ v) (ht : 0 ≤ t) : γ v t ≤ v := by
  exact (mul_le_of_le_one_right (div_nonneg hv (zero_le_one.trans (le_max_left _ _)))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_min (mul_nonneg hv ht)
      zero_le_one)))).trans (div_le_self hv (le_max_left _ _))

theorem survival_le (hm : 0 ≤ m) (hmv : m ≤ v) (t : ℝ) :
    m * exp (-(t*m)) ≤ γ v t := by
  rcases (hm.trans hmv).eq_or_lt with he | hv
  · subst v
    simp [le_antisymm hmv hm,γ]
  by_cases h : v*t ≤ 1
  · rw [gamma_early h,← le_div_iff₀ (Real.exp_pos _),mul_div_assoc,← Real.exp_sub]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hv.le)
    nlinarith [mul_nonneg (sub_nonneg.mpr hmv) (sub_nonneg.mpr h)]
  · rw [gamma_late (le_of_not_ge h) hv,Real.exp_neg,← div_eq_mul_inv]
    have hp : 0 < t := pos_of_mul_pos_right (lt_trans zero_lt_one (not_le.mp h)) hv.le
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      show m*(exp 1*t) = (t*m)*exp 1 by ring,← le_div_iff₀ (Real.exp_pos 1),← Real.exp_sub]
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith

theorem gamma_max (hv : 0 ≤ v) (ht : 0 ≤ t) :
    IsGreatest ((fun m => m * exp (-(t*m))) '' Icc 0 v) (γ v t) := by
  refine ⟨?_,?_⟩
  · rcases le_or_gt (v*t) 1 with h | h
    · exact ⟨v,⟨hv,le_rfl⟩,by simp only [gamma_early h,mul_comm t]⟩
    have hv' := pos_of_mul_pos_left (zero_lt_one.trans h) ht
    have ht' := pos_of_mul_pos_right (zero_lt_one.trans h) hv
    refine ⟨1/t,⟨by positivity,(div_le_iff₀ ht').mpr h.le⟩,?_⟩
    dsimp
    rw [gamma_late h.le hv', mul_one_div_cancel ht'.ne',Real.exp_neg]
    ring
  · rintro _ ⟨m,⟨hm,hmv⟩,rfl⟩
    exact survival_le hm hmv t

theorem H_eq (v : ℝ) (hu : 0 ≤ u) : H v u = ∫ t in Ioo 0 u, γ v t := by
  rw [H,intervalIntegral.integral_of_le hu,integral_Ioc_eq_integral_Ioo]

theorem H_nn (hv : 0 ≤ v) (hu : 0 ≤ u) : 0 ≤ H v u := by
  rw [H_eq v hu]
  exact integral_nonneg (gamma_nn hv)

theorem H_early (hv : 0 ≤ v) (hu : 0 ≤ u) (h : v*u ≤ 1) :
    H v u = 1 - exp (-(v*u)) := by
  have hd : ∀ x ∈ Set.uIcc 0 u, HasDerivAt (fun y => -exp (-(v*y))) (γ v x) x := by
    rw [uIcc_of_le hu]
    intro x hx
    rw [gamma_early ((mul_le_mul_of_nonneg_left hx.2 hv).trans h)]
    convert (((hasDerivAt_id' x).const_mul v).neg.exp).neg using 1
    simp only [Pi.neg_apply]
    ring
  rw [H,intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((gamma_cont _).intervalIntegrable _ _)]
  simp
  ring

theorem H_late (hv : 0 < v) (h : 1 ≤ v*u) :
    H v u = 1 + (log (v*u) - 1)/exp 1 := by
  have h₀ : 0 < 1/v := by positivity
  have h₁ : 1/v ≤ u := (div_le_iff₀ hv).mpr (by rwa [mul_comm])
  have hd : ∀ x ∈ Set.uIcc (1/v) u,
      HasDerivAt (fun y => log (v*y) / exp 1) (γ v x) x := by
    rw [uIcc_of_le h₁]
    intro x hx
    have hx' := h₀.trans_le hx.1
    rw [gamma_late (by simpa [mul_comm] using (div_le_iff₀ hv).mp hx.1) hv]
    convert ((((hasDerivAt_id' x).const_mul v).log
      (by positivity : v*x ≠ 0)).div_const (exp 1)) using 1
    field_simp
  have e := H_early hv.le h₀.le (by rw [mul_one_div_cancel hv.ne'])
  rw [H] at e
  rw [H,← intervalIntegral.integral_add_adjacent_intervals
    ((gamma_cont v).intervalIntegrable 0 (1/v)) ((gamma_cont v).intervalIntegrable _ _),
    e,intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((gamma_cont _).intervalIntegrable _ _),
    mul_one_div_cancel hv.ne',Real.log_one,Real.exp_neg]
  ring

end RsaFormal.ForceFront.Late
