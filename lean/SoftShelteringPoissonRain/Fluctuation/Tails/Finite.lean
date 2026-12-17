import SoftShelteringPoissonRain.Fluctuation.Tails.Polynomial

/-! # Finite-time factorial series with the first-ratio geometric majorant -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Grid

def finiteRate (z : ℝ) (j : ℕ) := 2*pathCost z (2*j+2)

def term (z : ℝ) (j : ℕ) := (32*(j:ℝ)+24) * (8*z)^(2*j+2) / (2*j+2).factorial

def tail76 (z : ℝ) (m : ℕ) := ∑' i : ℕ, term z (i+m)

def ratio (z : ℝ) (j : ℕ) :=
  (1+32/(32*(j:ℝ)+24)) * (8*z)^2 / ((2*j+3)*(2*j+4))

variable {z : ℝ} {m j : ℕ}

theorem term_eq (z j) : shellFactor j * finiteRate z j = term z j := by
  unfold finiteRate pathCost shellFactor term
  rw [mul_pow,show 2*j+2-1 = 2*j+1 by omega,pow_succ (8:ℝ) (2*j+1)]
  ring

theorem finite_nonneg (hz : 0 ≤ z) (j) : 0 ≤ finiteRate z j := by
  unfold finiteRate pathCost; positivity

theorem term_nonneg (hz : 0 ≤ z) (j) : 0 ≤ term z j := by unfold term; positivity

theorem ratio_nonneg (z j) : 0 ≤ ratio z j := by unfold ratio; positivity

theorem term_step (z j) : term z (j+1) = ratio z j * term z j := by
  unfold term ratio
  rw [show 2*(j+1)+2 = 2*j+2 + 1 + 1 by omega,
    Nat.factorial_succ (2*j+2+1),Nat.factorial_succ (2*j+2),
    pow_succ (8*z) (2*j+2+1),pow_succ (8*z) (2*j+2)]
  push_cast
  have h : (2*(j:ℝ)+2+1) = (2*(j:ℝ)+3) := by ring
  rw [h,show 2*(j:ℝ)+3+1 = 2*(j:ℝ)+4 by ring]
  field_simp
  ring

theorem ratio_le (z) (h : m ≤ j) : ratio z j ≤ ratio z m := by
  unfold ratio
  gcongr

theorem ratio_eventually (z) : ∃ m, ratio z m < 1 := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((8*z)^2)
  refine ⟨m,?_⟩
  unfold ratio
  have he : 1+32/(32*(m:ℝ)+24) ≤ 3 := by
    rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right he (sq_nonneg (8*z)),Nat.cast_nonneg (α := ℝ) m]

theorem term_summable (hz : 0 ≤ z) : Summable (term z) := by
  obtain ⟨m,hm⟩ := ratio_eventually z
  refine summable_of_ratio_norm_eventually_le hm ?_
  filter_upwards [eventually_ge_atTop m] with i hi
  rw [Real.norm_of_nonneg (term_nonneg hz _),Real.norm_of_nonneg (term_nonneg hz _),term_step]
  exact mul_le_mul_of_nonneg_right (ratio_le z hi) (term_nonneg hz _)

theorem finite_series (hz : 0 ≤ z) (m : ℕ) :
    HasSum (fun i : ℕ => shellFactor (i+m)*finiteRate z (i+m)) (tail76 z m) := by
  simp_rw [term_eq]
  exact ((summable_nat_add_iff m).mpr (term_summable hz)).hasSum

theorem geometric (hz : 0 ≤ z) (h : ratio z m < 1) :
    tail76 z m ≤ term z m / (1-ratio z m) := by
  have he (i : ℕ) : term z (i+m) ≤ term z m * (ratio z m)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_add,term_step,pow_succ,mul_comm (ratio z (i+m)),← mul_assoc]
      exact mul_le_mul ih (ratio_le z (by omega)) (ratio_nonneg _ _)
        (mul_nonneg (term_nonneg hz _) (pow_nonneg (ratio_nonneg _ _) _))
  rw [div_eq_mul_inv]
  exact hasSum_le he ((summable_nat_add_iff m).mpr (term_summable hz)).hasSum
    ((hasSum_geometric_of_lt_one (ratio_nonneg _ _) h).mul_left _)

theorem tail76_limit (hz : 0 ≤ z) : Tendsto (tail76 z) atTop (nhds 0) := by
  have h := (term_summable hz).hasSum.tendsto_sum_nat
  have he (k) : tail76 z k = (∑' i, term z i) - ∑ i ∈ Finset.range k, term z i := by
    rw [← (term_summable hz).sum_add_tsum_nat_add k,add_sub_cancel_left]; rfl
  unfold tail76 at *
  simp_rw [he] at *
  simpa using (tendsto_const_nhds (x := ∑' i, term z i)).sub h

theorem disk_check : tail76 1 16 < 973/100000000 := by
  refine lt_of_le_of_lt (geometric (by norm_num) (by norm_num [ratio])) ?_
  norm_num [term,ratio,Nat.factorial]

end RsaFormal.ForceFront.Fluctuation
