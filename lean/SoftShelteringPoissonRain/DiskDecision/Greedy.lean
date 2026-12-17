import SoftShelteringPoissonRain.DiskDecision.LocalVolume

/-! # Simultaneously paying the rank demand in nested contact layers -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {α β : Type} [Fintype α]

def joinedRows (f : α → V) (g : β → V) (B : Finset β) : α ⊕ ↥B → V :=
  Sum.elim f (fun e => g e.val)

def combined (f : α → V) (g : β → V) (B : Finset β) := range f ∪ g '' (B : Set β)

def enoughRows (f : α → V) (g : β → V) (B : Finset β) :=
  Fintype.card α + B.card ≤ rowRank (combined f g B)

variable {f : α → V} {g : β → V} {B E : Finset β}

omit [Fintype α] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] in
theorem joined_range (f : α → V) (g : β → V) (B : Finset β) :
    range (joinedRows f g B) = combined f g B := by
  ext v
  constructor
  · rintro ⟨i|i,rfl⟩
    · exact .inl ⟨i,rfl⟩
    · exact .inr ⟨i.val,i.property,rfl⟩
  · rintro (⟨i,rfl⟩|⟨i,hi,rfl⟩)
    · exact ⟨.inl i,rfl⟩
    · exact ⟨.inr ⟨i,hi⟩,rfl⟩

omit [FiniteDimensional ℝ V] in
theorem enoughRows.independent (h : enoughRows f g B) :
    LinearIndependent ℝ (joinedRows f g B) := by
  rw [linearIndependent_iff_card_le_finrank_span,Fintype.card_sum,Fintype.card_coe,joined_range]
  exact h

omit [FiniteDimensional ℝ V] in
theorem enoughRows.eq (h : enoughRows f g B) :
    rowRank (combined f g B) = Fintype.card α + B.card := by
  rw [← joined_range,rowRank,finrank_span_eq_card h.independent,Fintype.card_sum,Fintype.card_coe]

theorem extend_rows (h : enoughRows f g B) (hs : B ⊆ E) :
    ∃ A : Finset β, B ⊆ A ∧ A ⊆ E ∧ enoughRows f g A ∧
      rowRank (combined f g E) ≤ Fintype.card α + A.card := by
  let T := E.powerset.filter (fun A => B ⊆ A ∧ enoughRows f g A)
  have ht : T.Nonempty := ⟨B,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,
    Finset.Subset.refl _,h⟩⟩
  obtain ⟨A,ha,hm⟩ := T.exists_max_image Finset.card ht
  obtain ⟨hat,hb,hh⟩ := Finset.mem_filter.mp ha
  have he := Finset.mem_powerset.mp hat
  refine ⟨A,hb,he,hh,le_trans (Submodule.finrank_mono (Submodule.span_le.mpr ?_)) hh.eq.le⟩
  rintro v (hf|⟨e,hle,rfl⟩)
  · exact Submodule.subset_span (.inl hf)
  by_contra hn
  have hne : e ∉ A := fun h => hn (Submodule.subset_span (.inr ⟨_,h,rfl⟩))
  have hu : combined f g (insert e A) = insert (g e) (combined f g A) := by
    simp only [combined,Finset.coe_insert,image_insert_eq,union_insert]
  have hi : enoughRows f g (insert e A) := by
    rw [enoughRows,Finset.card_insert_of_notMem hne,hu,← add_assoc,← hh.eq]
    exact rank_step hn
  have hl := hm _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (Finset.insert_subset hle he),hb.trans (Finset.subset_insert _ _),hi⟩)
  rw [Finset.card_insert_of_notMem hne] at hl
  omega

variable [Fintype β]

def layer (d : β → ℕ) (k : ℕ) := Finset.univ.filter fun e => k < d e

theorem layer_anti (d : β → ℕ) {i j : ℕ} (h : i ≤ j) : layer d j ⊆ layer d i :=
  fun _ he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.trans_lt (Finset.mem_filter.mp he).2⟩

theorem pay_layers (d : β → ℕ) (L : ℕ) (need : ℕ → ℕ)
    (he : enoughRows f g ∅)
    (h : ∀ k < L, Fintype.card α + need k ≤ rowRank (combined f g (layer d k))) :
    ∃ B : Finset β, enoughRows f g B ∧ (∑ k ∈ Finset.range L, need k) ≤ ∑ e ∈ B, d e := by
  have hi (k : ℕ) (hk : k ≤ L) : ∃ B : Finset β, B ⊆ layer d k ∧ enoughRows f g B ∧
      ∀ j, k ≤ j → j < L → need j ≤ (B.filter (fun e => j < d e)).card := by
    induction hk using Nat.decreasingInduction with
    | self => exact ⟨∅,Finset.empty_subset _,he,fun _ h₁ h₂ => (h₂.not_ge h₁).elim⟩
    | of_succ k hk ih =>
      obtain ⟨B,hb,hi,hp⟩ := ih
      obtain ⟨A,hba,ha,hi,hh⟩ := extend_rows hi (hb.trans (layer_anti d k.le_succ))
      refine ⟨A,ha,hi,fun j hj hL => ?_⟩
      rcases hj.eq_or_lt with rfl|hj
      · rw [Finset.filter_true_of_mem (fun e he => (Finset.mem_filter.mp (ha he)).2)]
        exact Nat.le_of_add_le_add_left ((h k hL).trans hh)
      · exact (hp j hj hL).trans (Finset.card_le_card (Finset.filter_subset_filter _ hba))
  obtain ⟨B,_,hb,hh⟩ := hi 0 (Nat.zero_le _)
  refine ⟨B,hb,le_trans (Finset.sum_le_sum (s := Finset.range L)
    (fun k hk => hh k (Nat.zero_le _) (Finset.mem_range.mp hk))) ?_⟩
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [← Finset.card_filter]
  exact le_trans (Finset.card_le_card (t := Finset.range (d e)) (fun _ h =>
    Finset.mem_range.mpr (Finset.mem_filter.mp h).2)) (Finset.card_range _).le

end RsaFormal.ForceFront.DiskDecision
