import SoftShelteringPoissonRain.Saturation.Limit

/-! # Restarting on the actual accepted positions at a deterministic time -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

variable {S : Scene} {Ω : Set Pose} {X Y : Sky} {t : ℝ} {p : Atom}

/-- The entire accepted pose configuration, not just its bounded observation. -/
def positions (S : Scene) (X : Sky) := Prod.fst '' winnersAt S X

def legalFuture (S : Scene) (U : Set Pose) : Sky := {q | ∀ p ∈ U, ¬ S.collide q.1 p}

theorem legalFuture_closed (S : Scene) (U : Set Pose) : IsClosed (legalFuture S U) := by
  have he : legalFuture S U = (Prod.fst ⁻¹' belt S U)ᶜ := by
    ext; simp [legalFuture,belt]
  rw [he]
  exact ((belt_open _ _).preimage continuous_fst).isClosed_compl

theorem legalFuture_meas (S : Scene) :
    MeasurableSet {z : Sample × Atom | z.2 ∈ legalFuture S (positions S (raw z.1))} := by
  have he (z : Sample × Atom) :
      z.2 ∈ legalFuture S (positions S (raw z.1)) ↔
        ∀ q ∈ raw z.1, chosen S (raw z.1) q → ¬ S.collide z.2.1 q.1 := by
    simp [legalFuture,positions,winnersAt]
  simp only [he]
  exact (all_marks measurable_fst
    (P := fun (z : Sample × Atom) q => chosen S (raw z.1) q → ¬ S.collide z.2.1 q.1)
    (((chosen_meas S).comp (measurable_fst.fst.prodMk measurable_snd)).imp
      (hit_comp S (u := fun z : (Sample × Atom) × Atom => z.1.2.1) (v := fun z => z.2.1)
        measurable_fst.snd.fst measurable_snd.fst).compl.mem)).setOf

theorem Ordered.eligible (ho : Ordered t X Y) (h : Causal S (X ∪ Y))
    (hy : p ∈ Y) (hp : chosen S (X ∪ Y) p) :
    p ∈ legalFuture S (positions S X) := by
  rintro _ ⟨q,hq,rfl⟩ hc
  rw [ho.winners h] at hq
  have ht : q.2 < p.2 := lt_of_lt_of_le hq.2 (le_of_not_gt (ho.2 hy))
  exact (decision h (Or.inr hy)).mp hp q hq.1.1 ⟨ht,hc⟩ hq.1.2

/-- Running on the new rain after deleting all poses blocked by the
past gives exactly the future part of the chronological decisions. -/
theorem restart (ho : Ordered t X Y) (h : Causal S (X ∪ Y)) :
    winnersAt S (X ∪ Y) = winnersAt S X ∪ winnersAt S (Y ∩ legalFuture S (positions S X)) := by
  let R := Y ∩ legalFuture S (positions S X)
  have hR : R ⊆ X ∪ Y := inter_subset_left.trans subset_union_right
  have he : ∀ p ∈ R, chosen S (X ∪ Y) p ↔ chosen S R p := by
    apply unique_decisions (h.sub hR)
    intro p hp
    rw [decision h (hR hp)]
    refine ⟨fun a q hq => a q (hR hq),?_⟩
    intro a q hq hpq hw
    rcases hq with hx|hy
    · have hc : q ∈ winnersAt S X := by
        rw [ho.winners h]
        exact ⟨⟨.inl hx,hw⟩,ho.1 hx⟩
      exact hp.2 _ ⟨q,hc,rfl⟩ hpq.2
    · exact a q ⟨hy,ho.eligible h hy hw⟩ hpq hw
  ext p
  constructor
  · rintro ⟨hx|hy,hp⟩
    · left; rw [ho.winners h]; exact ⟨⟨.inl hx,hp⟩,ho.1 hx⟩
    · have hr : p ∈ R := ⟨hy,ho.eligible h hy hp⟩
      exact .inr ⟨hr,(he p hr).mp hp⟩
  · rintro (hp|⟨hr,hp⟩)
    · rw [ho.winners h] at hp
      exact hp.1
    · exact ⟨hR hr,(he p hr).mpr hp⟩

theorem position_mem (h : RegularRain S Ω X) {u} (hu : u ∈ S.F) :
    u ∈ positions S X ↔ u ∈ seen S X := by
  rw [seen_mem h]
  exact ⟨by rintro ⟨⟨_,s⟩,h,rfl⟩; exact ⟨hu,s,h⟩,
    by rintro ⟨_,s,hs⟩; exact ⟨_,hs,rfl⟩⟩

theorem legalFuture_iff {B : Set Pose} (hs : Shield S Ω B)
    (h : RegularRain S Ω X) (hb : p.1 ∈ B) (hp : p.1 ∈ S.F) :
    p ∈ legalFuture S (positions S X) ↔ p.1 ∈ free S (seen S X) := by
  constructor
  · intro hm
    exact ⟨hp,fun q hq => hm _ ((position_mem h ((seen_legal h).1 q hq)).mpr hq)⟩
  · rintro ⟨_,hm⟩ _ ⟨q,hq,rfl⟩ hc
    exact hm q.1 ((position_mem h (hs p.1 hb q.1 (h.2.2 hq.1).1 hc)).mp ⟨q,hq,rfl⟩) hc

theorem replay_meas (S : Scene) :
    Measurable (fun z : Sample × Sample =>
      cut (legalFuture S (positions S (raw z.1))) z.2) := by
  refine Measurable.of_eval fun k => ?_
  exact (keep_joint (D := fun x => legalFuture S (positions S (raw x)))
    (legalFuture_meas S)).comp (f := fun z : Sample × Sample => (z.1,z.2 k))
      (measurable_fst.prodMk ((measurable_pi_apply _).comp measurable_snd))

theorem restart_hit (C : Set Pose) (ho : Ordered t X Y) (h : Causal S (X ∪ Y)) :
    struck S C (X ∪ Y) ↔ struck S C X ∨ struck S C (Y ∩ legalFuture S (positions S X)) := by
  unfold struck
  rw [restart ho h]
  simp only [mem_union,or_and_right,exists_or]

end RsaFormal.ForceFront.Saturation
