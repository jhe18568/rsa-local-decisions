import SoftShelteringPoissonRain.Pocket.Across

/-! # A surviving proposal in the pocket forces a real local acceptance -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {z : Point} {a : Box} {X Y : Sky} {t u : ℝ}

def snapshot (z : Point) (t : ℝ) (X : Sky) := seen (arena z) (past t X)

def quiet (a : Box) (u : ℝ) (Y : Sky) := ∀ p ∈ Y, p.2 < u → p.1 ∉ hole a

theorem nearby (h : Fits z a) {p q : Pose} (hp : p ∈ hole a) (hq : q ∈ plane)
    (hc : (arena z).collide p q) : q ∈ (arena z).F := by
  have h₁ := euclid_tri q.2 p.2 (origin a)
  rw [euclid_sym q.2 p.2] at h₁
  exact ⟨hq,(euclid_tri q.2 (origin a) z).trans_lt
    (by linarith [h.close,hp.1.2,h.1.small.2,(Disk.collision rfl _ _).mp hc])⟩

theorem present_after (hr : RegularRain (arena z) plane (X ∪ Y))
    (ho : Ordered t X Y) (hi : present a (seen (arena z) X)) (ht : t ≤ u) :
    present a (snapshot z u (X ∪ Y)) :=
  hi.mono (by simpa only [ho.past_eq,snapshot] using seen_mono hr ht)

theorem still (hr : RegularRain (arena z) plane (X ∪ Y)) (ho : Ordered t X Y)
    (hw : waiting a (seen (arena z) X)) (hs : quiet a u Y) :
    waiting a (snapshot z u (X ∪ Y)) := by
  intro p hp ha
  obtain ⟨hf,s,hp',hu⟩ := (before_mem hr).mp hp
  rcases hp'.1 with hx|hy
  · have hh : (p,s) ∈ winnersAt (arena z) X := by rw [ho.winners hr.1]; exact ⟨hp',ho.1 hx⟩
    exact hw p ((seen_mem (hr.sub subset_union_left)).mpr ⟨hf,s,hh⟩) ha
  · exact hs _ hy hu ha

theorem quiet_iff (h : Fits z a) (hr : RegularRain (arena z) plane (X ∪ Y))
    (ho : Ordered t X Y) (hi : present a (seen (arena z) X))
    (hw : waiting a (seen (arena z) X)) (ht : t ≤ u) :
    quiet a u Y ↔ waiting a (snapshot z u (X ∪ Y)) := by
  refine ⟨still hr ho hw,?_⟩
  intro hh p hp he hq
  have hi' := present_after hr ho hi ht
  have hl : Legal (arena z) (snapshot z u (X ∪ Y)) := seen_legal (hr.sub inter_subset_left)
  have hf := unblocked h hl hi' hh hq
  have hc : chosen (arena z) (X ∪ Y) p := by
    refine (decision hr.1 (.inr hp)).mpr ?_
    intro q hm hd hw
    have hF := nearby h hq (hr.2.2 hm).1 hd.2
    exact hf.2 q.1 ((before_mem hr).mpr ⟨hF,q.2,⟨hm,hw⟩,hd.1.trans he⟩) hd.2
  exact hh _ ((before_mem hr).mpr ⟨hf.1,p.2,⟨.inr hp,hc⟩,he⟩) hq

theorem center_first (h : Fits z a) (hd : euclid (origin a) z < 1/8)
    (hr : RegularRain (arena z) plane (X ∪ Y)) (ho : Ordered t X Y)
    (hi : present a (seen (arena z) X)) (hw : waiting a (seen (arena z) X)) (ht : t ≤ u) :
    quiet a u Y ↔ snapshot z u (X ∪ Y) ∉ (query z).I := by
  rw [quiet_iff h hr ho hi hw ht]
  exact ⟨no_old_hit h (seen_legal (hr.sub inter_subset_left)) (present_after hr ho hi ht),
    fun hn p hp ha => hn ⟨p,hp,center_covers h.1 hd ha⟩⟩

theorem full {Z : State} (h : Fits z a) (hi : present a Z)
    (hn : ¬ waiting a Z) : (query z).v Z = 0 := by
  unfold waiting at hn
  push Not at hn
  obtain ⟨p,hp,hp'⟩ := hn
  rw [Zone.v]
  refine measure_mono_null (t := ∅) ?_ measure_empty
  exact fun _ hq => (hq.2.2 p hp (h.1.clique (h.only_cover hq.1 (avoids hq.2 hi)) hp')).elim

theorem cross_first (h : Fits z a) (hd : crosses z a)
    (hr : RegularRain (arena z) plane (X ∪ Y)) (ho : Ordered t X Y)
    (hi : present a (seen (arena z) X)) (hw : waiting a (seen (arena z) X)) (ht : t ≤ u) :
    quiet a u Y ↔ snapshot z u (X ∪ Y) ∈ (query z).A := by
  have hi' := present_after hr ho hi ht
  rw [quiet_iff h hr ho hi hw ht]
  exact ⟨undecided h hd (seen_legal (hr.sub inter_subset_left)) hi',
    fun h' => by_contra fun hn => h'.1.ne' (full h hi' hn)⟩

end RsaFormal.ForceFront.Pocket
