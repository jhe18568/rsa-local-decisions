import SoftShelteringPoissonRain.Saturation.Void

/-! # Positive opportunity cannot survive all future rain at a fixed site -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

open SoftSheltering Filter
variable {S : Scene} {Ω B : Set Pose} {t : ℝ} {X Y : Sky}

/-- This is a geometric containment condition, automatic for a bounded
domain observed in its entirety. -/
def Shield (S : Scene) (Ω B : Set Pose) :=
  ∀ p ∈ B, ∀ q ∈ Ω, S.collide p q → q ∈ S.F

theorem Shield.mono {A : Set Pose} (h : Shield S Ω B) (ha : A ⊆ B) :
    Shield S Ω A := fun p hp => h p (ha hp)

def remains (S : Scene) (B : Set Pose) (X : Sky) :=
  0 < S.window.μ (B ∩ free S (seen S X))

theorem remains_meas (S : Scene) (hB : MeasurableSet B) :
    MeasurableSet {ω | remains S B (raw ω)} := by
  have h : Measurable (fun a : CloudP => S.window.μ (B ∩ free S (cfg a))) :=
    measurable_measure_prodMk_left ((hB.preimage measurable_snd).inter (free_joint S))
  exact seen_meas S (B := {Y | 0 < S.window.μ (B ∩ free S Y)})
    (measurableSet_lt measurable_const h)

theorem remains_before (h : RegularRain S Ω X) (hr : remains S B X) (t : ℝ) :
    remains S B (past t X) := by
  apply lt_of_lt_of_le hr
  refine measure_mono ?_
  rintro p ⟨hp,hf,h⟩
  exact ⟨hp,hf,fun q hq => h q (before_sub ‹RegularRain S Ω X› t hq)⟩

def after (S : Scene) (t : ℝ) (X : Sky) :=
  ∃ p ∈ winnersAt S X, p.1 ∈ S.F ∧ t ≤ p.2

theorem after_meas (S : Scene) (t : ℝ) : Measurable (fun ω => after S t (raw ω)) := by
  have he (ω) : after S t (raw ω) ↔
      ∃ p ∈ raw ω, chosen S (raw ω) p ∧ p.1 ∈ S.F ∧ t ≤ p.2 := by
    simp [after,winnersAt,and_assoc]
  simp_rw [he]
  exact search measurable_id ((chosen_meas S).and
    ((S.borel.mem.comp measurable_snd.fst).and (measurableSet_le measurable_const measurable_snd.snd).mem))

theorem no_after (h : RegularRain S Ω X) (he : seen S (past t X) = seen S X) :
    ¬ after S t X := by
  rintro ⟨p,hp,hf,ht⟩
  have hm : p.1 ∈ seen S (past t X) := he.symm ▸ ((seen_mem h).mpr ⟨hf,p.2,hp⟩)
  obtain ⟨_,s,hs,hs'⟩ := (before_mem h).mp hm
  have hn : p ≠ (p.1,s) := fun e => (hs'.trans_le ht).ne' (congrArg Prod.snd e)
  exact winners_compatible h.1 h.2.1 hp hs hn (self_hit S p.1)

theorem later_effect (hg : Shield S Ω B) (h : RegularRain S Ω X)
    {p : Atom} (hp : p ∈ X) (ht : t ≤ p.2) (ha : p.1 ∈ B ∩ free S (seen S (past t X))) :
    after S t X := by
  by_cases hw : chosen S X p
  · exact ⟨p,⟨hp,hw⟩,ha.2.1,ht⟩
  rw [decision h.1 hp] at hw
  push Not at hw
  obtain ⟨q,hq,hp',hc⟩ := hw
  have hf := hg p.1 ha.1 q.1 (h.2.2 hq).1 hp'.2
  refine ⟨q,⟨hq,hc⟩,hf,le_of_not_gt fun he => ?_⟩
  exact ha.2.2 q.1 ((before_mem h).mpr ⟨hf,q.2,⟨hq,hc⟩,he⟩) hp'.2

theorem after_restart (hsub : S.F ⊆ Ω) (hg : Shield S Ω B)
    (hB : MeasurableSet B) {u : ℝ} (hu : 0 ≤ u)
    (X : Sky) (hx : X ⊆ earlier u) :
    ∀ᵐ y ∂fresh Ω u, RegularRain S Ω (X ∪ raw y) →
      remains S B (X ∪ raw y) → after S u (X ∪ raw y) := by
  by_cases hp : 0 < S.window.μ (B ∩ free S (seen S X))
  · have hpart : B ∩ free S (seen S X) ⊆ S.F := fun _ h => h.2.1
    have hr := future_hit (hB.inter (free_meas S _)) (S.bounded.subset hpart) (hpart.trans hsub) hu
      (hp.trans_eq (local_measure hpart))
    filter_upwards [hr,fresh_support Ω u] with y hy hf
    obtain ⟨p,hp,hv⟩ := hy
    intro h _
    refine later_effect hg h (.inr hp) (le_of_not_gt (hf hp)) ?_
    rwa [(show Ordered u X (raw y) from ⟨hx,hf⟩).past_eq]
  · filter_upwards [fresh_support Ω u] with y hy
    intro h hr
    have ha := remains_before h hr u
    rw [(show Ordered u X (raw y) from ⟨hx,hy⟩).past_eq] at ha
    exact (hp ha).elim

/-- Independence is used at the deterministic t. The live set is fixed
for the inner integral over all future proposals. -/
theorem after_ae (hΩ : MeasurableSet Ω) (hsub : S.F ⊆ Ω) (hg : Shield S Ω B)
    (hB : MeasurableSet B) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂law Ω, remains S B (raw ω) → after S t (raw ω) := by
  refine split_ae t (P := fun X => remains S B X → after S t X)
    ((remains_meas S hB).mem.imp (after_meas S t)).setOf ?_
  filter_upwards [old_support Ω t,full_ae t (P := RegularRain S Ω) (regular_meas S hΩ) (regular S hΩ)] with x hx hu
  filter_upwards [hu,after_restart hsub hg hB ht _ hx] with y h hy
  exact hy h

/-- Countably many deterministic cuts suffice. No future independence
is assumed at the last local change. -/
theorem cleared (hΩ : MeasurableSet Ω) (hsub : S.F ⊆ Ω) (hg : Shield S Ω B)
    (hB : MeasurableSet B) :
    ∀ᵐ ω ∂law Ω, ¬ remains S B (raw ω) := by
  filter_upwards [regular S hΩ,ae_all_iff.mpr fun n : ℕ => after_ae hΩ hsub hg hB
    (Nat.cast_nonneg n)] with ω h he
  obtain ⟨n,hn⟩ := (tendsto_natCast_atTop_atTop.eventually (stabilizes h)).exists
  exact fun hr => no_after h hn (he n hr)

end RsaFormal.ForceFront.Saturation
