import SoftShelteringPoissonRain.DiskDecision.SeparatedRank

/-! # A late designated arrival can be charged even after an earlier fill -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {ι : Type} [Fintype ι] [LinearOrder ι] {E : Edges ι}
  {x : Table ι} {p : Point} {w : ι → ℝ} {y : ι}

/-- A single ordinary contact cannot carry a radius row. A radius
supported on just two sites requires their separation to be two. -/
theorem radial_not_edge (hr : Radial x p w) (h : Contact x E)
    {i j} (he : (i,j) ∈ E) :
    radiusRow x p w ∉ Submodule.span ℝ {edge x (i,j)} := by
  intro hn
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hn
  have hij := (h.time (i,j) he).ne
  have hs (k) (hk : w k ≠ 0) : k = i ∨ k = j := by
    by_contra! h'
    apply hr.nonzero hk
    rw [← ht,Pi.smul_apply,edge_eval _ hij,ite_eq_right h'.1,ite_eq_right h'.2,smul_zero]
  have hi : w i ≠ 0 := by
    obtain ⟨k,hk,hn⟩ := hr.not_single j
    exact ((hs k hk).resolve_right hn) ▸ hk
  have hj : w j ≠ 0 := by
    obtain ⟨k,hk,hn⟩ := hr.not_single i
    exact ((hs k hk).resolve_left hn) ▸ hk
  have hl := (hr.diameter h.inj hj hi hij hs).distance (hr.unit i hi)
  have hd : euclid (x i) (x j) = 1 := h.dist _ he
  linarith

omit [LinearOrder ι] in
theorem radial_nonzero (hr : Radial x p w) : radiusRow x p w ≠ 0 := by
  obtain ⟨i,hi⟩ := hr.some_weight
  exact fun he => hr.nonzero hi (congrFun he i)

theorem late_min_rank (hr : Radial x p w) (h : Contact x E) (hne : E.Nonempty) :
    2 ≤ rowRank (insert (radiusRow x p w) (rows x E)) := by
  obtain ⟨⟨i,j⟩,he⟩ := hne
  let e := edge x (i,j)
  have hs : e ≠ 0 := by
    intro hn
    have hh := congrFun hn i
    have hij : i ≠ j := (h.time (i,j) he).ne
    rw [show e = edge x (i,j) from rfl,edge_eval _ hij,ite_eq_left rfl,Pi.zero_apply] at hh
    exact hij (h.inj (sub_eq_zero.mp hh))
  have hb : ({e} : Set (Table ι)) ⊆ rows x E := singleton_subset_iff.mpr ⟨_,he,rfl⟩
  have he' := rank_mono (show insert (radiusRow x p w) {e} ⊆ insert (radiusRow x p w) (rows x E) from
    insert_subset_insert hb)
  refine le_trans ?_ ((rank_step (radial_not_edge hr h he)).trans he')
  have ht : e ∉ Submodule.span ℝ (∅ : Set (Table ι)) := by simpa
  have hi := rank_step ht
  rw [insert_empty_eq] at hi
  change 2 ≤ rowRank {e} + 1
  omega

theorem late_unfilled_head (hr : Radial x p w) (h : Contact x E) (hy : y ∈ heads E)
    (hp : x y ≠ p) : weight E + 2 ≤ rowRank (insert (radiusRow x p w) (rows x E)) := by
  have hm := contact_rank h
  by_cases hn : (heads E).card ≤ 1
  · have ha := rank_step (last_independent h (one_head hn hy) hp hr)
    have hb := Finset.card_pos.mpr (show (heads E).Nonempty from ⟨y,hy⟩)
    omega
  · have ha := rank_mono (subset_insert (radiusRow x p w) (rows x E))
    omega

theorem late_rank (hr : Radial x p w) (h : Contact x E) (hp : x y ≠ p) :
    weight E + 1 + (if y ∈ heads E then 1 else 0) ≤
      rowRank (insert (radiusRow x p w) (rows x E)) ∧
    (E.Nonempty → 2 ≤ rowRank (insert (radiusRow x p w) (rows x E))) := by
  refine ⟨?_,late_min_rank hr h⟩
  split
  · rename_i he
    rw [add_assoc]
    exact late_unfilled_head hr h he hp
  · have hm := rank_mono (subset_insert (radiusRow x p w) (rows x E))
    rcases E.eq_empty_or_nonempty with h₀|⟨e,he⟩
    · subst E
      have ht : radiusRow x p w ∉ Submodule.span ℝ (rows x ∅) := by
        simpa [rows] using radial_nonzero hr
      refine le_trans ?_ (rank_step ht)
      simp [weight,heads]
    · have hn := Finset.card_pos.mpr (show (heads E).Nonempty from ⟨_,head_mem he⟩)
      have hh := contact_rank h
      omega

end RsaFormal.ForceFront.DiskDecision
