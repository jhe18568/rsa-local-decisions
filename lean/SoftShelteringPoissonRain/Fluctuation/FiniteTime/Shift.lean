import SoftShelteringPoissonRain.Fluctuation.Boundary.Normalize

/-! # Uniformizing a finite real matrix and taking a certified lower entry -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Clock
open scoped Matrix.Norms.Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def entry (i j : ι) : Matrix ι ι ℝ →L[ℝ] ℝ :=
  ⟨Matrix.entryLinearMap ℝ ℝ i j,continuous_id.matrix_elem i j⟩

def propagator (B : Matrix ι ι ℝ) (t : ℝ) := NormedSpace.exp (t • B)

theorem entry_deriv (B : Matrix ι ι ℝ) (t : ℝ) (i j : ι) :
    HasDerivAt (fun x => propagator B x i j) ((B * propagator B t) i j) t :=
  (entry i j).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' B t)

theorem entry_zero (B : Matrix ι ι ℝ) (i j : ι) :
    propagator B 0 i j = if i = j then 1 else 0 := by
  rw [propagator,zero_smul,NormedSpace.exp_zero,Matrix.one_apply]

def shifted (B : Matrix ι ι ℝ) (a : ℝ) := B + a • (1 : Matrix ι ι ℝ)

theorem shifted_identity (B : Matrix ι ι ℝ) (t a : ℝ) :
    propagator B t = Real.exp (-(a*t)) • propagator (shifted B a) t := by
  have h : t • B = t • shifted B a + (-(a*t)) • (1 : Matrix ι ι ℝ) := by
    rw [shifted,smul_add,smul_smul,mul_comm t,neg_smul,add_neg_cancel_right]
  have hc : Commute (t • shifted B a) ((-(a*t)) • (1 : Matrix ι ι ℝ)) :=
    (Commute.one_right _).smul_right _
  have he : NormedSpace.exp ((-(a*t)) • (1 : Matrix ι ι ℝ)) =
      Real.exp (-(a*t)) • (1 : Matrix ι ι ℝ) := by
    rw [Real.exp_eq_exp_ℝ,← Algebra.algebraMap_eq_smul_one,
      ← Algebra.algebraMap_eq_smul_one,NormedSpace.algebraMap_exp_comm]
    rfl
  rw [propagator,propagator,h]
  erw [NormedSpace.exp_add_of_commute hc,he,mul_smul_comm,mul_one]
  rfl

def coefficient (B : Matrix ι ι ℝ) (t a : ℝ) (i j : ι) (n : ℕ) :=
  ((t • shifted B a)^n) i j / (n.factorial:ℝ)

def partialPrice (B : Matrix ι ι ℝ) (t a : ℝ) (i j : ι) (l : ℕ) :=
  ∑ n ∈ Finset.range (l+1), coefficient B t a i j n

theorem entry_series (B : Matrix ι ι ℝ) (t a : ℝ) (i j : ι) :
    HasSum (coefficient B t a i j) (propagator (shifted B a) t i j) := by
  have h := (entry i j).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • shifted B a))
  refine h.congr_fun (fun n => ?_)
  change coefficient B t a i j n = ((n.factorial:ℝ)⁻¹ • (t • shifted B a)^n) i j
  rw [coefficient,Matrix.smul_apply,smul_eq_mul,div_eq_inv_mul]

theorem coeff_nonneg {B : Matrix ι ι ℝ} {t a : ℝ} (ht : 0 ≤ t)
    (h : ∀ i j, 0 ≤ shifted B a i j) (i j) (n : ℕ) :
    0 ≤ coefficient B t a i j n := by
  have hp (k : ℕ) (i j) : 0 ≤ ((t • shifted B a)^k) i j := by
    induction k generalizing i with
    | zero => rw [pow_zero,Matrix.one_apply]; split <;> norm_num
    | succ k ih =>
      rw [pow_succ',Matrix.mul_apply]
      exact Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg ht (h _ _)) (ih _)
  exact div_nonneg (hp _ _ _) (Nat.cast_nonneg _)

theorem series_lower {B : Matrix ι ι ℝ} {t a e : ℝ} (ht : 0 ≤ t)
    (h : ∀ i j, 0 ≤ shifted B a i j) (he : e ≤ Real.exp (-(a*t))) (i j l) :
    e * partialPrice B t a i j l ≤ propagator B t i j := by
  have hn := coeff_nonneg ht h i j
  rw [shifted_identity B t a,Matrix.smul_apply,smul_eq_mul]
  exact mul_le_mul he (sum_le_hasSum _ (fun n _ => hn n) (entry_series B t a i j))
    (Finset.sum_nonneg (fun n _ => hn n)) (Real.exp_pos _).le

theorem partial_limit (B : Matrix ι ι ℝ) (t a : ℝ) (i j : ι) :
    Tendsto (fun l => Real.exp (-(a*t)) * partialPrice B t a i j l) atTop
      (nhds (propagator B t i j)) := by
  rw [shifted_identity B t a,Matrix.smul_apply,smul_eq_mul]
  exact ((entry_series B t a i j).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul _

end Clock

end RsaFormal.ForceFront.Fluctuation
