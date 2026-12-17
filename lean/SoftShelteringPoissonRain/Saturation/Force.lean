import SoftShelteringPoissonRain.Saturation.Miss

/-! # Positive-probability patterns decide in either direction -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

namespace Zone
variable {S : Scene} (Z : Zone S) {Y U : State} {n : ℕ}

variable {Ω : Set Pose} {X Y : Sky} {t : ℝ}

/-- All protected proposals in the first unit slab are accepted when
they are mutually compatible and were legal at its beginning. -/
theorem group_taken (he : Z.Encloses Ω) (hs : ∀ q ∈ Y, t < q.2)
    (h : RegularRain S Ω (X ∪ Y))
    (hl : ∀ q ∈ Y ∩ Z.slabSet t 1, q.1 ∈ Z.C ∪ Z.H ∧ q.1 ∈ free S (seen S X))
    (hc : together S (Y ∩ Z.slabSet t 1)) :
    Y ∩ Z.slabSet t 1 ⊆ winnersAt S (Y ∩ legalFuture S (positions S X)) := by
  rintro p hp
  obtain ⟨ha,hf⟩ := hl p hp
  have hx : RegularRain S Ω X := h.sub subset_union_left
  have he' := (legalFuture_iff he.2 hx ha hf.1 (p := p)).mpr hf
  have hr : Causal S (Y ∩ legalFuture S (positions S X)) :=
    h.1.sub (inter_subset_left.trans subset_union_right)
  refine ⟨⟨hp.1,he'⟩,(decision hr ⟨hp.1,he'⟩).mpr ?_⟩
  intro q hq hpred _
  have hw := he.neighbor ha (h.2.2 (.inr hq.1)).1 hpred.2
  exact hc p hp q ⟨hq.1,hw,hs q hq.1,hpred.1.trans hp.2.2.2⟩
    (fun e => hpred.1.ne' (congrArg Prod.snd e)) hpred.2

theorem next_success (he : Z.Encloses Ω) {y : Sample} (hs : ∀ q ∈ raw y, t < q.2)
    (h : RegularRain S Ω (X ∪ raw y))
    (hw : Z.success (seen S X) (raw y ∩ Z.slabSet t 1)) :
    y ∈ Z.next (positions S X) := by
  obtain ⟨p,hp⟩ := hw.1
  have hl := Z.group_taken he hs h
    (fun q hq => ⟨.inl (hw.2.1 q hq).1,(hw.2.1 q hq).2⟩) hw.2.2
  exact ⟨p,hl hp,(hw.2.1 p hp).1⟩

theorem next_block (he : Z.Encloses Ω) {y : Sample} (hx : X ⊆ earlier t)
    (hs : ∀ q ∈ raw y, t < q.2) (h : RegularRain S Ω (X ∪ raw y))
    (hz : Z.v (seen S (past (t+1) (X ∪ raw y))) = 0 → ¬ Z.laterHit (t+1) (X ∪ raw y))
    (hb : Z.block (seen S X) (raw y ∩ Z.slabSet t 1)) :
    y ∉ Z.next (positions S X) := by
  have ho : Ordered t X (raw y) := ⟨hx,fun q hq => (hs q hq).not_gt⟩
  have hl := Z.group_taken he hs h
    (fun q hq => ⟨.inr (hb.1 q hq).1,(hb.1 q hq).2⟩) hb.2.1
  have h₀ : Z.v (seen S (past (t+1) (X ∪ raw y))) = 0 := by
    refine measure_mono_null ?_ hb.2.2
    have hsub := seen_mono h (le_add_of_nonneg_right zero_le_one : t ≤ t+1)
    rw [ho.past_eq] at hsub
    intro p hp
    refine ⟨Z.V_anti hsub hp,?_⟩
    intro q hq
    have hw : q ∈ winnersAt S (X ∪ raw y) := by rw [restart ho h.1]; exact .inr (hl hq)
    exact hp.2.2 _ ((before_mem h).mpr ⟨Z.H_sub (hb.1 q hq).1,q.2,hw,hq.2.2.2⟩)
  intro hg
  obtain ⟨q,hq,ht,hc⟩ := (Z.next_iff ho h.1).mp hg
  rcases lt_or_ge q.2 (t+1) with hu|hu
  · have hq' := hq.1.resolve_left (fun h' => ht.not_gt (hx h'))
    exact Z.H_out (hb.1 q ⟨hq',Z.C_in hc,hs _ hq',hu⟩).1 hc
  · exact hz h₀ ⟨q,hq,hu,hc⟩

end Zone
end RsaFormal.ForceFront.Saturation
