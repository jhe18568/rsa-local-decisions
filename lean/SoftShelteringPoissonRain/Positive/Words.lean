import SoftShelteringPoissonRain.Positive.Term

/-! # Finite enumeration by block sizes with no repeated or omitted compositions -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Task

def choices (n : ℕ) : Finset (List ℕ) :=
  insert [] ((Finset.range n).attach.biUnion fun i =>
    (choices (n-(i.val+1))).image (List.cons i.val))
termination_by n
decreasing_by have := Finset.mem_range.mp i.property; omega

theorem mem_choices (l : List ℕ) (n : ℕ) : l ∈ choices n ↔ size l ≤ n := by
  induction l generalizing n with
  | nil => rw [choices]; simp [size]
  | cons k l ih =>
    rw [choices,Finset.mem_insert,Finset.mem_biUnion,size]
    constructor
    · rintro (h|⟨i,_,hi⟩)
      · cases h
      obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hi
      obtain ⟨hk,rfl⟩ := List.cons.inj he
      have := (ih _).mp hv
      have := Finset.mem_range.mp i.property
      omega
    · intro h
      let i : ↥(Finset.range n) := ⟨k,Finset.mem_range.mpr (by omega)⟩
      exact .inr ⟨i,Finset.mem_attach _ _,Finset.mem_image.mpr
        ⟨l,(ih _).mpr (by dsimp [i]; omega),rfl⟩⟩

theorem choices_sum (n : ℕ) (f : List ℕ → ℝ≥0∞) :
    ∑ l ∈ choices n, f l = f [] +
      ∑ k ∈ Finset.range n, ∑ l ∈ choices (n-(k+1)), f (k::l) := by
  let A := fun i : ↥(Finset.range n) => (choices (n-(i.val+1))).image (List.cons i.val)
  have hn : [] ∉ (Finset.range n).attach.biUnion A := by simp [A]
  have hd : ((Finset.range n).attach : Set ↥(Finset.range n)).PairwiseDisjoint A := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro l hi hj
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨_,_,he⟩ := Finset.mem_image.mp hj
    exact hij (Subtype.ext (List.cons.inj he).1.symm)
  rw [choices,Finset.sum_insert hn,Finset.sum_biUnion hd,
    ← Finset.sum_attach (Finset.range n) (fun k => ∑ l ∈ choices (n-(k+1)), f (k::l))]
  exact congrArg (f [] + ·) (Finset.sum_congr rfl fun _ _ =>
    Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2))

variable {Q : Task} {S : Scene}

theorem step_sum (hb : Q.Borel) (S : Scene) (k m : ℕ) :
    Q.step S (fun L => ∑ l ∈ choices m, L.total S l) k =
      ∑ l ∈ choices m, Q.total S (k::l) := by
  let f := fun l (x : RowT (k+1)) => if Q.legal S x then
    Q.delta S x * (Q.next S x).total S l else 0
  have hf (l) : Measurable (f l) :=
    Measurable.ite (hb.const.legal S measurable_id).setOf
      ((hb.const.delta S measurable_id).mul ((hb.const.next S measurable_id).total S l))
      measurable_const
  simp_rw [total_cons hb S k]
  unfold step
  rw [← lintegral_finsetSum (choices m) (fun l _ => hf l)]
  apply lintegral_congr
  intro x
  by_cases h : Q.legal S x <;> simp [f,h,Finset.mul_sum]

theorem expansion (hv : Q.Valid) (hb : Q.Borel) (S : Scene) (n : ℕ) :
    Q.mass S n = ∑ l ∈ choices n, Q.total S l := by
  induction n using Nat.strong_induction_on generalizing Q with
  | h n ih =>
    rw [budget hv hb,choices_sum,total_nil]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun k hk => ?_)
    rw [← step_sum hb]
    apply lintegral_congr
    intro x
    have := Finset.mem_range.mp hk
    simp only [ih _ (show n-(k+1)<n by omega) (next_valid Q S x) (hb.next S x)]

theorem total_finite (hv : Q.Valid) (hb : Q.Borel) (S : Scene) (l : List ℕ) :
    Q.total S l ≠ ⊤ := by
  have hf : Q.mass S (size l) < ⊤ := measure_lt_top _ _
  rw [expansion hv hb,ENNReal.sum_lt_top] at hf
  exact (hf l ((mem_choices _ _).mpr le_rfl)).ne

end Task

end RsaFormal.ForceFront.Positive
