import SoftShelteringPoissonRain.DiskDecision.Incoming

/-! # All layers of the contact filtration have three spare rows once there are three heads -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {ι : Type} [LinearOrder ι] [Fintype ι] {E : Edges ι} {x : Table ι} {i j k : ι}

theorem Contact.in_edge (h : Contact x E) (hi : i ∈ incoming E j) :
    edge x (i,j) j = x j - x i := by
  have h₁ : i < j := h.time _ (mem_incoming.mp hi)
  rw [edge_eval _ h₁.ne,ite_eq_right h₁.ne',ite_eq_left rfl]

theorem last_first (h : Contact x E) (hj : ∀ e ∈ E, e.2 ≤ j) (hi : i ∈ incoming E j) :
    edge x (i,j) ∉ Submodule.span ℝ (rows x (dropHead E j)) := by
  intro hn
  have he := drop_zero h hj hn
  rw [h.in_edge hi] at he
  exact (h.time _ (mem_incoming.mp hi)).ne (h.inj (sub_eq_zero.mp he).symm)

theorem last_opposite (h : Contact x E) (hj : ∀ e ∈ E, e.2 ≤ j)
    (hi : i ∈ incoming E j) (hk : k ∈ incoming E j) (hn : i ≠ k)
    (he : edge x (k,j) ∈ Submodule.span ℝ (insert (edge x (i,j)) (rows x (dropHead E j)))) :
    Opp (x j) (x i) (x k) := by
  obtain ⟨t,u,hu,he⟩ := Submodule.mem_span_insert.mp he
  have hm := congrFun he j
  rw [h.in_edge hk,Pi.add_apply,Pi.smul_apply,h.in_edge hi,drop_zero h hj hu,add_zero] at hm
  apply unit_collinear ((euclid_sym _ _).trans (h.dist _ (mem_incoming.mp hi)))
    ((euclid_sym _ _).trans (h.dist (k,j) (mem_incoming.mp hk))) (h.inj.ne hn)
  have he' : x k - x j = t • (x i - x j) := by
    rw [← neg_sub (x j) (x k),hm,← smul_neg,neg_sub]
  rw [he']
  simp [det]; ring

theorem last_rank (h : Contact x E) (hj : ∀ e ∈ E, e.2 ≤ j) (hm : j ∈ heads E) :
    rowRank (rows x (dropHead E j)) + fee (incoming E j).card ≤ rowRank (rows x E) := by
  let A := rows x (dropHead E j)
  have hsub (i) (hi : i ∈ incoming E j) : edge x (i,j) ∈ rows x E :=
    ⟨_,mem_incoming.mp hi,rfl⟩
  have hle (i) (hi : i ∈ incoming E j) : insert (edge x (i,j)) A ⊆ rows x E :=
    insert_subset (hsub i hi) (rows_mono (drop_sub _ _))
  unfold fee
  by_cases hc : 2 < (incoming E j).card
  · obtain ⟨i,hi,k,hk,l,hl,hik,hil,hkl⟩ := Finset.two_lt_card.mp hc
    let B := insert (edge x (i,j)) A
    have hex : ∃ k ∈ incoming E j, edge x (k,j) ∉ Submodule.span ℝ B := by
      by_contra! hn
      have h₁ := last_opposite h hj hi hk hik (hn k hk)
      have h₂ := last_opposite h hj hi hl hil (hn l hl)
      exact hkl (h.inj (sub_left_inj.mp (Eq.trans h₁ (Eq.symm h₂))))
    obtain ⟨m,hmu,hs⟩ := hex
    have h₁ := rank_step (last_first h hj hi)
    have h₂ := (rank_step hs).trans (rank_mono (insert_subset (hsub m hmu) (hle i hi)))
    change _ + 1 ≤ rowRank B at h₁
    omega
  · obtain ⟨i,hi⟩ := head_iff.mp hm
    have h₁ := (rank_step (last_first h hj hi)).trans (rank_mono (hle i hi))
    omega

theorem contact_rank {E : Edges ι} (h : Contact x E) :
    weight E + min (heads E).card 3 ≤ rowRank (rows x E) := by
  by_cases hc : (heads E).card ≤ 3
  · rw [min_eq_left hc,star_rank h hc]
    exact weight_le E
  have hn : (heads E).Nonempty := Finset.card_pos.mp (by omega)
  let j := (heads E).max' hn
  have hj : j ∈ heads E := Finset.max'_mem _ hn
  have hd : (heads (dropHead E j)).card = (heads E).card - 1 := by
    rw [drop_heads,Finset.card_erase_of_mem hj]
  have ih := contact_rank (E := dropHead E j) (h.sub (drop_sub E j))
  have he := last_rank h (fun e he => Finset.le_max' _ _ (head_mem he)) hj
  rw [← weight_drop hj]
  omega
termination_by (heads E).card
decreasing_by
  rw [drop_heads,Finset.card_erase_of_mem (Finset.max'_mem _ hn)]
  omega

end RsaFormal.ForceFront.DiskDecision
