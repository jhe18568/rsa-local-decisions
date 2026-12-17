import SoftShelteringPoissonRain.Fluctuation.FiniteTime.Alternating

/-! # State matrix with a unit jump to the next segment and individual row erasures -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Clock

abbrev State (m : ℕ) (U : Rows) := Fin (m+1) × ↥U.powerset

variable {m k : ℕ} {J U : Rows}

def state (m : ℕ) (U : Rows) (k : ℕ) (J : Rows) : State m U :=
  (⟨min k m,Nat.lt_succ_of_le (min_le_right _ _)⟩,⟨J ∩ U,Finset.mem_powerset.mpr Finset.inter_subset_right⟩)

theorem state_eq (hk : k ≤ m) (hj : J ⊆ U) :
    (state m U k J).1.val = k ∧ (state m U k J).2.val = J :=
  ⟨min_eq_left hk,Finset.inter_eq_left.mpr hj⟩

theorem state_surj (x : State m U) : state m U x.1.val x.2.val = x := by
  obtain ⟨a,b⟩ := state_eq (Nat.le_of_lt_succ x.1.isLt) (Finset.mem_powerset.mp x.2.property)
  exact Prod.ext (Fin.ext a) (Subtype.ext b)

theorem state_size (m U) : Fintype.card (State m U) = (m+1)*2^U.card := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Finset.card_powerset]

def matrix (p : Seq) (d : Rates) (m : ℕ) (U : Rows) : Matrix (State m U) (State m U) ℝ :=
  Matrix.of fun x y => jump p d x.2.val x.1.val (fun i I => if state m U i I = y then 1 else 0)

def component (p : Seq) (d : Rates) (m : ℕ) (U : Rows) (k : ℕ) (J : Rows) (t : ℝ) :=
  propagator (matrix p d m U) t (state m U k J) (state m U 0 ∅)

theorem component_zero (p d) (hk : k ≤ m) (hj : J ⊆ U) :
    component p d m U k J 0 = if k = 0 ∧ J = ∅ then 1 else 0 := by
  have he : state m U k J = state m U 0 ∅ ↔ k = 0 ∧ J = ∅ := by
    obtain ⟨a,b⟩ := state_eq hk hj
    obtain ⟨u,v⟩ := state_eq (Nat.zero_le m) (Finset.empty_subset U)
    constructor
    · intro h; rw [h,u] at a; rw [h,v] at b; exact ⟨a.symm,b.symm⟩
    · rintro ⟨rfl,rfl⟩; rfl
  simp only [component,entry_zero,he]

theorem product (p d) (hk : k ≤ m) (hj : J ⊆ U) (A : Matrix (State m U) (State m U) ℝ) (y) :
    (matrix p d m U * A) (state m U k J) y =
      jump p d J k (fun i I => A (state m U i I) y) := by
  obtain ⟨a,b⟩ := state_eq hk hj
  rw [Matrix.mul_apply]
  simp only [matrix,Matrix.of_apply,a,b,jump,sub_mul,add_mul,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,Finset.sum_mul]
  congr 1
  · congr 1
    · by_cases h : k = 0 <;> simp [h,ite_mul]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => by
        simp only [mul_assoc,ite_mul,one_mul,zero_mul,← Finset.mul_sum,Finset.sum_ite_eq,
          Finset.mem_univ,ite_true]
  · simp only [mul_assoc,ite_mul,one_mul,zero_mul,← Finset.mul_sum,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true]

theorem component_deriv (p d) (hk : k ≤ m) (hj : J ⊆ U) (t) :
    HasDerivAt (component p d m U k J)
      (jump p d J k (fun i I => component p d m U i I t)) t := by
  have h := entry_deriv (matrix p d m U) t (state m U k J) (state m U 0 ∅)
  rw [product p d hk hj] at h
  exact h

end Clock

end RsaFormal.ForceFront.Fluctuation
