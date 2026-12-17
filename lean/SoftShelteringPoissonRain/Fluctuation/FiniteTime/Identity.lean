import SoftShelteringPoissonRain.Fluctuation.FiniteTime.Matrix

/-! # Deriving the matrix entry and the maximal diagonal shift -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Clock

variable {m k : ℕ} {J U : Rows} {d : Rates} {p : Seq} {a : ℝ}

/-- Uniqueness proved by induction on the remaining stages and rows.
No probabilistic interpretation of the matrix is assumed. -/
theorem component_price (p d) (hk : k ≤ m) (hj : J ⊆ U) :
    component p d m U k J = price p d J k := by
  induction k using Nat.strong_induction_on generalizing J with
  | h k ih =>
    induction J using Finset.strongInductionOn with
    | _ J jh =>
      let b := fun t => (if k = 0 then 0 else price p d J (k-1) t) +
        ∑ j ∈ J, d j k * price p d (J.erase j) k t
      refine scalar_unique (b := b) (a := combinedRate p d J k) ?_ (price_deriv p d J k)
        (by rw [component_zero p d hk hj,price_zero])
      intro t
      refine (component_deriv p d hk hj t).congr_deriv ?_
      have he : (if k = 0 then 0 else component p d m U (k-1) J t) =
          (if k = 0 then 0 else price p d J (k-1) t) := by
        split
        · rfl
        · rw [ih _ (by omega : k-1 < k) (by omega) hj]
      have hh (j) (h : j ∈ J) : component p d m U k (J.erase j) =
          price p d (J.erase j) k :=
        jh _ (Finset.erase_ssubset h) (Finset.erase_subset _ _ |>.trans hj)
      rw [jump,he]
      unfold b
      congr 2
      refine Finset.sum_congr rfl fun j h => ?_
      rw [hh j h]

def upper (p : Seq) (d : Rates) (m : ℕ) (U : Rows) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m+1) => combinedRate p d U i

theorem upper_ge (p d U) (hk : k ≤ m) : combinedRate p d U k ≤ upper p d m U :=
  Finset.le_sup' (fun i : Fin (m+1) => combinedRate p d U i)
    (Finset.mem_univ (⟨k,Nat.lt_succ_of_le hk⟩ : Fin (m+1)))

theorem shifted_nonneg (hd : ∀ j ∈ U, ∀ k ≤ m, 0 ≤ d j k)
    (ha : upper p d m U ≤ a) (x y : State m U) : 0 ≤ shifted (matrix p d m U) a x y := by
  have hj := Finset.mem_powerset.mp x.2.property
  have hk := Nat.le_of_lt_succ x.1.isLt
  have h : combinedRate p d x.2 x.1 ≤ a :=
    (add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg hj
      (fun j h _ => hd j h _ hk))).trans ((upper_ge p d U hk).trans ha)
  simp only [shifted,Matrix.add_apply,matrix,Matrix.of_apply,jump,state_surj,
    Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  have hp : 0 ≤ ∑ j ∈ x.2.val, d j x.1 *
      (if state m U x.1 (x.2.val.erase j) = y then 1 else 0) :=
    Finset.sum_nonneg fun j h => mul_nonneg (hd j (hj h) _ hk) (by split <;> norm_num)
  split_ifs <;> simp only [mul_one,mul_zero] at * <;> linarith

theorem lower (hd : ∀ j ∈ U, ∀ k ≤ m, 0 ≤ d j k) (ha : upper p d m U ≤ a)
    {e t : ℝ} (ht : 0 ≤ t) (he : e ≤ Real.exp (-(a*t))) (l) :
    e * partialPrice (matrix p d m U) t a (state m U m U) (state m U 0 ∅) l ≤
      price p d U m t := by
  rw [← component_price p d (le_refl m) (Finset.Subset.refl U)]
  exact series_lower ht (shifted_nonneg hd ha) he _ _ _

end Clock

end RsaFormal.ForceFront.Fluctuation
