import SoftShelteringPoissonRain.Positive.Converge

/-! # A single raw hit event for overlapping targets and all ages -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

/-- ∞ keeps the entire rain. Finite windows use the strict deterministic
cut. The positive-time input never contains a prescribed endpoint. -/
def active (t : ℝ≥0∞) : Sky := {p | ENNReal.ofReal p.2 < t}

theorem active_meas (t) : MeasurableSet (active t) :=
  measurableSet_lt measurable_snd.ennreal_ofReal measurable_const

@[simp] theorem active_all : active ⊤ = univ :=
  eq_univ_of_forall fun _ => ENNReal.ofReal_lt_top

@[simp] theorem active_zero : active 0 = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun p => (not_lt_zero : ¬ ENNReal.ofReal p.2 < 0)

theorem active_finite {t : ℝ} (ht : 0 < t) :
    active (ENNReal.ofReal t) = earlier t := by
  ext p
  exact ENNReal.ofReal_lt_ofReal_iff ht

theorem active_down {p q : Atom} {t} (hp : p ∈ active t) (he : q.2 ≤ p.2) :
    q ∈ active t := lt_of_le_of_lt (ENNReal.ofReal_le_ofReal he) hp

def eventAt (S : Scene) (Ω C : Set Pose) (t : ℝ≥0∞) (X : Sky) :=
  ∃ p ∈ winnersAt S (X ∩ space Ω), p.1 ∈ C ∧ p ∈ active t

def hitEvent (S : Scene) (Ω C : Set Pose) (t : ℝ≥0∞) :=
  {ω | eventAt S Ω C t (raw ω)}

def hitProb (S : Scene) (Ω C : Set Pose) (t : ℝ≥0∞) := storm.real (hitEvent S Ω C t)

def emptyProb (S : Scene) (Ω C : Set Pose) (t : ℝ≥0∞) := storm.real (hitEvent S Ω C t)ᶜ

def hit (Ω C : Set Pose) (t : ℝ≥0∞) (z : Point) (r d : ℝ) : Task where
  D := Ω
  V := C
  A := ∅
  plain := False
  mark := space C ∩ active t
  outer := fun i => around z (span r d (i+1))

def miss (Ω C : Set Pose) (t : ℝ≥0∞) (z : Point) (r d : ℝ) : Task where
  D := Ω \ C
  V := (Ω \ C) ∩ around z (r+d)
  A := space C ∩ active t
  plain := True
  mark := ∅
  outer := fun i => around z (span (r+d) d (i+1))

variable {S : Scene} {Ω C : Set Pose} {X : Sky} {z : Point} {r d : ℝ} {t : ℝ≥0∞}

theorem hit_valid (hs : C ⊆ Ω) (t z r d) : (hit Ω C t z r d).Valid :=
  ⟨hs,fun _ h => h.elim⟩

theorem miss_valid (Ω C t z r d) : (miss Ω C t z r d).Valid :=
  ⟨inter_subset_left,fun _ h h' => h'.2 h.1⟩

theorem hit_borel (ho : MeasurableSet Ω) (hc : MeasurableSet C) (t z r d) :
    (hit Ω C t z r d).Borel :=
  ⟨ho,hc,MeasurableSet.empty,(hc.preimage measurable_fst).inter (active_meas t),
    fun _ => around_meas _ _⟩

theorem miss_borel (ho : MeasurableSet Ω) (hc : MeasurableSet C) (t z r d) :
    (miss Ω C t z r d).Borel :=
  ⟨ho.diff hc,(ho.diff hc).inter (around_meas _ _),
    (hc.preimage measurable_fst).inter (active_meas t),MeasurableSet.empty,fun _ => around_meas _ _⟩

theorem hit_iff (S : Scene) (Ω C t z r d X) :
    (hit Ω C t z r d).pass S X ↔ eventAt S Ω C t X :=
  ⟨fun h => h.1.resolve_left id,fun h => ⟨.inr h,fun _ _ e => e.elim⟩⟩

theorem event_meas (S : Scene) (ho : MeasurableSet Ω) (hc : MeasurableSet C) (t) :
    MeasurableSet (hitEvent S Ω C t) := by
  simpa only [hit_iff,hitEvent] using ((hit_borel ho hc t 0 0 0).pass S).setOf

theorem prob_sum (S : Scene) (ho : MeasurableSet Ω) (hc : MeasurableSet C) (t) :
    hitProb S Ω C t + emptyProb S Ω C t = 1 := by
  rw [hitProb,emptyProb,measureReal_compl (event_meas S ho hc t),add_sub_cancel,probReal_univ]

theorem hit_on_cut (h : Causal S X) (Ω C t) :
    eventAt S Ω C t X ↔ struck S C ((X ∩ space Ω) ∩ active t) := by
  have he (p) (hp : p ∈ X ∩ space Ω) (ht : p ∈ active t) :
      chosen S (X ∩ space Ω) p ↔ chosen S ((X ∩ space Ω) ∩ active t) p := by
    have hd := h.sub (show X ∩ space Ω ⊆ X from inter_subset_left)
    rw [decision hd hp,decision (hd.sub inter_subset_left) ⟨hp,ht⟩]
    have he' := earlier_eq hd (Y := (X ∩ space Ω) ∩ active t) inter_subset_left (t := p.2)
      (fun _ h' e => ⟨h',active_down ht e.le⟩)
    exact ⟨fun hh q hq he h' => hh q hq.1 he ((he' q hq.1 he.1).mpr h'),
      fun hh q hq he h' => hh q ⟨hq,active_down ht he.1.le⟩ he ((he' q hq he.1).mp h')⟩
  exact ⟨fun ⟨p,hp,hc,ht⟩ => ⟨p,⟨⟨hp.1,ht⟩,(he p hp.1 ht).mp hp.2⟩,hc⟩,
    fun ⟨p,⟨⟨hp,ht⟩,h'⟩,hc⟩ => ⟨p,⟨hp,(he p hp ht).mpr h'⟩,hc,ht⟩⟩

end RsaFormal.ForceFront.Positive
