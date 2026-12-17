import SoftShelteringPoissonRain.Late.Average

/-! # Explicit finite radius and time divisions at prescribed tolerance -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Late
open Window Midpoint

open Local SoftSheltering

open Real (exp log)
variable {n J D r M b : ℕ} {T v ε x : ℝ}

private theorem factorial_tail (hx : 0 ≤ x) (h : 2 * exp 1 * x ≤ n) :
    x^n / n.factorial ≤ 1 / (2:ℝ)^n := by
  have hb : (n:ℝ)^n ≤ exp 1 ^ n * n.factorial := by
    rw [Real.exp_one_pow,← div_le_iff₀ (by positivity)]
    exact Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg _) _
  have he := (pow_le_pow_left₀ (by positivity) h n).trans hb
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < exp 1 ^ n)).mp
  convert he using 1
  ring

/-- The factor 4 includes the two choices of side per cell. -/
theorem spatial_tail (J D r : ℕ) (hv : 0 ≤ v) (hT : 0 ≤ T)
    (hc : 4 * exp 1 * D * H v T ≤ (r+2:ℝ)) :
    spatial J D r v T ≤ J / (2:ℝ)^(r+2) := by
  have hh := H_nn hv hT
  have hcount : J * D * (D-1)^r ≤ J * D^(r+2) := by
    rcases Nat.eq_zero_or_pos D with h | hd
    · simp [h]
    calc
      _ ≤ J * D * D^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
      _ = J * D^(r+1) := by ring
      _ ≤ J * D^(r+2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd (by omega))
  have hx : 0 ≤ (D:ℝ)*(2*H v T) := by positivity
  have ht := factorial_tail (n := r+2) hx (by push_cast; linarith only [hc])
  refine (min_le_right _ _).trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcount)
    (by positivity)).trans ?_)
  rw [Nat.cast_mul,Nat.cast_pow,mul_assoc,← mul_div_assoc,← mul_pow]
  exact (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg J)).trans_eq (by ring)

def toleranceDepth (J : ℕ) (ε : ℝ) := ⌈log (J/ε) / log 2⌉₊

theorem tail_depth (he : 0 < ε) (h : toleranceDepth J ε ≤ n) :
    (J:ℝ) / 2^n ≤ ε := by
  rcases Nat.eq_zero_or_pos J with hj|hj
  · simp [hj,he.le]
  rw [toleranceDepth,Nat.ceil_le,div_le_iff₀ (Real.log_pos (by norm_num)),← Real.log_pow,
    Real.log_le_log_iff (by positivity) (by positivity),div_le_iff₀ he] at h
  rwa [div_le_iff₀ (by positivity),mul_comm]

def rings (J D : ℕ) (v T ε : ℝ) :=
  max 2 (max ⌈4 * exp 1 * D * H v T⌉₊ (toleranceDepth J ε)) - 2

theorem rings_ok (J D : ℕ) (hv : 0 ≤ v) (hT : 0 ≤ T) (he : 0 < ε) :
    spatial J D (rings J D v T ε) v T ≤ ε := by
  have h₁ : ⌈4 * exp 1 * D * H v T⌉₊ ≤ rings J D v T ε + 2 := by unfold rings; omega
  have h₂ : toleranceDepth J ε ≤ rings J D v T ε + 2 := by unfold rings; omega
  apply le_trans (spatial_tail _ _ _ hv hT ?_) (tail_depth he h₂)
  simpa only [Nat.cast_add,Nat.cast_ofNat] using Nat.ceil_le.mp h₁

theorem divisions_ok (he : 0 < ε) (hb : 0 < b) (h : Real.sqrt (3*M/(8*ε)) ≤ b) :
    3 * (M:ℝ) / (8 * (b:ℝ)^2) ≤ ε := by
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt (by positivity),div_le_iff₀ (by positivity)] at hh
  rw [div_le_iff₀ (by positivity)]
  linarith only [hh]

def divisions (M : ℕ) (ε : ℝ) := max 1 ⌈Real.sqrt (3*M/(8*ε))⌉₊

theorem divisions_pos (M : ℕ) (ε : ℝ) : 0 < divisions M ε :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem time_ok (M : ℕ) (he : 0 < ε) :
    3 * (M:ℝ) / (8 * (divisions M ε:ℝ)^2) ≤ ε :=
  divisions_ok he (divisions_pos _ _) (Nat.ceil_le.mp (le_max_right _ _))

end RsaFormal.ForceFront.Late
