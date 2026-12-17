import SoftShelteringPoissonRain.Late.Potential

/-! # The change across one chronological input -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Late
open Window Midpoint

open Local
namespace Targets
variable {S : Scene} {α : Type} [Fintype α] (L : Targets S α) {u t v : ℝ} {n : ℕ}

variable {a : Rain} {j : Fin a.1} {i : α}

/-- j is the only input between its own time (inclusive) and u (exclusive). -/
def Last (a : Rain) (u : ℝ) (j : Fin a.1) :=
  (a.2 j).2 < u ∧ ∀ k, (a.2 k).2 < u → k = j ∨ (a.2 k).2 < (a.2 j).2

omit [Fintype α] in
theorem found_last (h : Last a u j) (i : α) :
    L.found i u a ↔ L.mark i a j ∨ L.found i (a.2 j).2 a := by
  constructor
  · rintro ⟨k,hk,ht⟩
    rcases h.2 k ht with rfl | e
    · exact .inl hk
    · exact .inr ⟨k,hk,e⟩
  · rintro (hj|⟨k,hk,ht⟩)
    · exact ⟨j,hj,h.1⟩
    · exact ⟨k,hk,ht.trans h.1⟩

omit [Fintype α] in
theorem stamp_same (h : Last a u j) (h' : ¬ L.mark i a j) :
    L.stamp u a i = L.stamp (a.2 j).2 a i := by
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : L.mark i a k
  · have hn : k ≠ j := fun he => h' (he ▸ hk)
    have he : (a.2 k).2 < u ↔ (a.2 k).2 < (a.2 j).2 :=
      ⟨fun ht => (h.2 k ht).resolve_left hn,fun ht => ht.trans h.1⟩
    simp only [he]
  · simp [hk]

omit [Fintype α] in
theorem stamp_insert (h : Last a u j) (hi : L.mark i a j) :
    L.stamp u a = Function.update (L.stamp (a.2 j).2 a) i (a.2 j).2 := by
  funext k
  by_cases he : k = i
  · subst k
    rw [Function.update_self,stamp,Finset.sum_eq_single j,ite_eq_left ⟨hi,h.1⟩]
    · intro l _ hl
      exact ite_eq_right fun h' => (h.2 l h'.2).elim hl (L.mark_unique h'.1 hi).not_lt
    · simp
  · rw [Function.update_of_ne he]
    exact L.stamp_same h (fun hk => he (L.separate hk.2 hi.2))

omit [Fintype α] in
theorem previous {K : Finset α} {A : Set (α → ℝ)} (h : Last a u j) (hi : L.mark i a j)
    (he : L.event K A u a) :
    L.event (K.erase i) (slice A i (a.2 j).2) (a.2 j).2 a := by
  refine ⟨?_,show Function.update (L.stamp (a.2 j).2 a) i (a.2 j).2 ∈ A from
    (L.stamp_insert h hi) ▸ he.2⟩
  intro k
  rw [Finset.mem_erase,← he.1 k,L.found_last h]
  by_cases hk : k = i
  · subst k
    refine iff_of_false ?_ (fun h₁ => h₁.1 rfl)
    rintro ⟨l,hl,ht⟩
    exact ht.ne (L.mark_unique hl hi)
  · exact ⟨fun h₁ => ⟨hk,.inr h₁⟩,fun h₁ =>
      h₁.2.resolve_left (fun h' => hk (L.separate h'.2 hi.2))⟩

private theorem hit_bound (K : Finset α) (A : Set (α → ℝ)) (h : Last a u j)
    (ht : 0 ≤ (a.2 j).2) (hi : L.mark i a j) (hiK : i ∈ K) :
    L.potential K A (a.2 j).2 u a ≤ L.gain K A i (a.2 j).2 a := by
  rw [potential]
  split
  · rename_i he
    rw [gain,V,potential,ite_eq_left (L.previous h hi he),← Real.exp_add,L.rate_erase hiK,
      mul_add,neg_add_cancel_left]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (L.rate_anti K a h.1.le) ht)
  · exact L.gain_nn _ _ _ _ _

omit [Fintype α] in
private theorem marked_sum (hi : L.mark i a j) (B : Finset α) (w : α → ℝ) :
    (∑ k ∈ B, if L.mark k a j then w k else 0) = if i ∈ B then w i else 0 := by
  have he (k) : L.mark k a j ↔ k = i :=
    ⟨fun hk => L.separate hk.2 hi.2,fun hk => hk.symm ▸ hi⟩
  simp only [he,Finset.sum_ite_eq']

/-- A mark in a pending cell destroys the potential. An input successful
only on a different side can reduce the masses but cannot create a mark. -/
theorem jump (K : Finset α) (A : Set (α → ℝ)) (h : Last a u j) (ht : 0 ≤ (a.2 j).2) :
    L.potential K A (a.2 j).2 u a +
      (∑ i ∈ Kᶜ, if L.mark i a j then L.V K A (a.2 j).2 a else 0) ≤
    L.V K A (a.2 j).2 a +
      ∑ i ∈ K, if L.mark i a j then L.gain K A i (a.2 j).2 a else 0 := by
  by_cases hp : ∃ i, L.mark i a j
  · obtain ⟨i,hi⟩ := hp
    rw [L.marked_sum hi _ (fun _ => L.V K A (a.2 j).2 a),
      L.marked_sum hi _ (fun k => L.gain K A k (a.2 j).2 a)]
    by_cases hiK : i ∈ K
    · rw [ite_eq_left hiK,ite_eq_right (by simpa using hiK : i ∉ Kᶜ),add_zero]
      exact (L.hit_bound K A h ht hi hiK).trans (le_add_of_nonneg_left (L.V_nn _ _ _ _))
    · have he : ¬ L.event K A u a := fun e => hiK ((e.1 i).mp ⟨j,hi,h.1⟩)
      rw [ite_eq_right hiK,ite_eq_left (Finset.mem_compl.mpr hiK),potential,
        ite_eq_right he,zero_add,add_zero]
  · have hn := not_exists.mp hp
    have he : L.event K A u a ↔ L.event K A (a.2 j).2 a := by
      rw [event,event,show L.stamp u a = L.stamp (a.2 j).2 a from
        funext (fun i => L.stamp_same h (hn i))]
      simp only [exactly,L.found_last h,hn,false_or]
    simp only [hn,ite_false,Finset.sum_const_zero,add_zero,V,potential]
    by_cases he' : L.event K A u a
    · rw [ite_eq_left he',ite_eq_left (he.mp he')]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (L.rate_anti K a h.1.le) ht)
    · rw [ite_eq_right he',ite_eq_right (mt he.mpr he')]

end Targets
end RsaFormal.ForceFront.Late
