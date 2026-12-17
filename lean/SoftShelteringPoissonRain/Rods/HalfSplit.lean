import SoftShelteringPoissonRain.Rods.FullLine

/-! # Spatial separation at a vacant left-endpoint interval on the real line -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real


variable {X Y D : Sky} {p : Atom} {b : ℝ}

def legalAgainst (p : Atom) (Y : Sky) :=
  ∀ q ∈ Y, q.2 < p.2 → 1 ≤ |coord p-coord q|

theorem unique_table (h : Good X) (hs : Y ⊆ X ∩ space lane)
    (hy : ∀ p ∈ X, p.1 ∈ lane → (p ∈ Y ↔ legalAgainst p Y)) : Y = accepted X := by
  have hu : ∀ p ∈ X, p ∈ Y ↔ p ∈ accepted X := by
    refine causal_induction h.1 fun p hp ih => ?_
    by_cases hd : p.1 ∈ lane
    · rw [hy p hp hd]
      change legalAgainst p Y ↔ p ∈ X ∧ won X p
      rw [and_iff_right hp,rule h hp hd]
      constructor
      · intro hr q hq ht
        by_contra! hl
        exact hl.not_ge (hr _ ((ih q hq.1 ⟨ht,dominates hd hq.2.1 hl⟩).mpr hq) ht)
      · intro hr q hq ht
        by_contra! hl
        exact hl.not_ge (hr _ ((ih q (hs hq).1 ⟨ht,dominates hd (hs hq).2 hl⟩).mp hq) ht)
    · exact iff_of_false (fun hh => hd (hs hh).2) (fun hh => hd hh.2.1)
  exact Subset.antisymm (fun p hp => (hu _ (hs hp).1).mp hp) (fun p hp => (hu _ hp.1).mpr hp)

/-- If no winner from the other side can interfere, independently
running this side produces precisely these winners. -/
theorem cut_table (h : Good X)
    (hd : ∀ p ∈ X ∩ D, ∀ q ∈ accepted X, q ∉ D → 1 ≤ |coord p-coord q|) :
    accepted X ∩ D = accepted (X ∩ D) := by
  refine unique_table (h.sub inter_subset_left)
    (fun _ hp => ⟨⟨hp.1.1,hp.2⟩,hp.1.2.1⟩) ?_
  intro p hp hl
  exact ⟨fun hh q hq => (rule h hp.1 hl).mp hh.1.2 q hq.1,
    fun hh => ⟨⟨hp.1,(rule h hp.1 hl).mpr (fun q hq ht =>
      (em (q ∈ D)).elim (fun hu => hh q ⟨hq,hu⟩ ht) (hd p hp q hq))⟩,hp.2⟩⟩

theorem half_rule (h : Good X) (hp : p ∈ X ∩ D) (hl : p.1 ∈ lane)
    (hd : ∀ q ∈ accepted (X ∩ Dᶜ), 1 ≤ |coord p-coord q|) :
    p ∈ accepted (X ∩ D) ∪ accepted (X ∩ Dᶜ) ↔
      legalAgainst p (accepted (X ∩ D) ∪ accepted (X ∩ Dᶜ)) := by
  have hr := rule (h.sub inter_subset_left) hp hl
  refine ⟨?_,fun hu => .inl ⟨hp,hr.mpr (fun q hq => hu _ (.inl hq))⟩⟩
  rintro (ha|ha) q (hq|hq) ht
  · exact hr.mp ha.2 q hq ht
  · exact hd q hq
  · exact (ha.1.2 hp.2).elim
  · exact (ha.1.2 hp.2).elim

theorem joined_table (h : Good X)
    (hl : ∀ p ∈ X ∩ D, ∀ q ∈ accepted (X ∩ Dᶜ), 1 ≤ |coord p-coord q|)
    (hr : ∀ p ∈ X ∩ Dᶜ, ∀ q ∈ accepted (X ∩ D), 1 ≤ |coord p-coord q|) :
    accepted (X ∩ D) ∪ accepted (X ∩ Dᶜ) = accepted X := by
  apply unique_table h
  · rintro _ (hp|hp) <;> exact ⟨hp.1.1,hp.2.1⟩
  intro p hp hd
  by_cases h' : p ∈ D
  · exact half_rule h ⟨hp,h'⟩ hd (hl _ ⟨hp,h'⟩)
  · rw [union_comm]
    simpa only [compl_compl] using half_rule (D := Dᶜ) h ⟨hp,h'⟩ hd
      (by rw [compl_compl]; exact hr _ ⟨hp,h'⟩)

def leftSide : Sky := {p | coord p < 0}

theorem leftSide_meas : MeasurableSet leftSide := measurableSet_lt coord_meas measurable_const

theorem left_quiet (hp : p ∈ leftSide) (hv : voidIn (-1) 0 X) (hw : p ∈ accepted X) :
    coord p ≤ -1 := le_of_not_gt fun h => hv p hw ⟨h,hp⟩

theorem right_quiet (hc : clean 0 X) (hp : p ∉ leftSide) (hv : voidIn 0 b X)
    (hw : p ∈ accepted X) : b ≤ coord p :=
  le_of_not_gt fun h => hv p hw ⟨lt_of_le_of_ne (le_of_not_gt hp) (hc _ hw.1).2.2.1.symm,h⟩

theorem half_void (h : Good X) (hc : clean 0 X) (hb : 1 ≤ b) :
    voidIn (-1) b X ↔ voidIn (-1) 0 (X ∩ leftSide) ∧ voidIn 0 b (X ∩ leftSideᶜ) := by
  constructor
  · intro hv
    have hl : voidIn (-1) 0 X := fun p hp hx => hv p hp ⟨hx.1,hx.2.trans_le (by linarith)⟩
    have hr : voidIn 0 b X := fun p hp hx => hv p hp ⟨by linarith [hx.1],hx.2⟩
    have he : accepted X ∩ leftSide = accepted (X ∩ leftSide) := by
      apply cut_table h
      intro p hp q hq hd
      rw [abs_sub_comm]
      exact le_trans (by linarith [show coord p < 0 from hp.2,right_quiet hc hd hr hq])
        (le_abs_self _)
    have he' : accepted X ∩ leftSideᶜ = accepted (X ∩ leftSideᶜ) := by
      apply cut_table h
      intro p hp q hq hd
      have hx : 0 ≤ coord p := le_of_not_gt hp.2
      exact le_trans (by linarith [left_quiet (not_not.mp hd) hl hq]) (le_abs_self _)
    unfold voidIn
    rw [← he,← he']
    exact ⟨fun p hp => hl p hp.1,fun p hp => hr p hp.1⟩
  · rintro ⟨hl,hr⟩
    have ha (q) (hq : q ∈ accepted (X ∩ leftSide)) := left_quiet hq.1.2 hl hq
    have hb' (q) (hq : q ∈ accepted (X ∩ leftSideᶜ)) :=
      right_quiet (hc.sub inter_subset_left) hq.1.2 hr hq
    have he : accepted (X ∩ leftSide) ∪ accepted (X ∩ leftSideᶜ) = accepted X := by
      refine joined_table h ?_ ?_
      · intro p hp q hq
        rw [abs_sub_comm]
        exact le_trans (by linarith [show coord p < 0 from hp.2,hb' q hq]) (le_abs_self _)
      · intro p hp q hq
        have hx : 0 ≤ coord p := le_of_not_gt hp.2
        exact le_trans (by linarith [ha q hq]) (le_abs_self _)
    unfold voidIn
    rw [← he]
    rintro p (hp|hp) hu
    · exact hu.1.not_ge (ha p hp)
    · exact hu.2.not_ge (hb' p hp)

end RsaFormal.ForceFront.Rods
