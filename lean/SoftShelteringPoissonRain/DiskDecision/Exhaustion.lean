import SoftShelteringPoissonRain.DiskDecision.MaterialClock
import SoftShelteringPoissonRain.DiskDecision.Packing

/-! # Removing spatial walls for the whole local history on one probability space -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


def inWindow (D : Set Pose) := cut (space D)

theorem window_law {D : Set Pose} (hd : MeasurableSet D) (hs : D ⊆ plane) :
    MeasurePreserving (inWindow D) (law plane) (law D) := by
  have he : (intensity plane).restrict (space D) = intensity D := by
    rw [intensity,intensity,Measure.restrict_restrict (show MeasurableSet (space D) from hd.preimage measurable_fst)]
    congr 1
    ext p
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hs h.1,h.2⟩⟩
  have h := cut_law_raw (intensity plane) (D := space D) (hd.preimage measurable_fst)
  exact ⟨h.measurable,h.map_eq.trans (by unfold law; congr 1)⟩

def exhausts (D : ℕ → Set Pose) := ∀ p ∈ plane, ∀ᶠ k in atTop, p ∈ D k

def agrees (z : Point) (X Y : Sky) :=
  ∀ p : Atom, p.1 ∈ (arena z).F →
    (p ∈ winnersAt (arena z) Y ↔ p ∈ winnersAt (arena z) X)

variable {z : Point} {D : ℕ → Set Pose} {X Y : Sky}

/-- It suffices to keep finitely many genuine winners. A rejected point
in the observation scene has an earlier blocker among those same winners,
even when the rejected proposal is arbitrarily late. -/
theorem agrees_of_keep (hr : RegularRain (arena z) plane X) (hs : Y ⊆ X)
    (hk : localTable z X ⊆ winnersAt (arena z) Y) : agrees z X Y := by
  intro p hp
  have hp' : euclid p.1.2 z < 3 := hp.2
  constructor
  · intro h
    have hh := hs h.1
    refine ⟨hh,(decision hr.1 hh).mpr ?_⟩
    intro q hq he hw
    have hv := (Disk.collision (S := arena z) rfl _ _).mp he.2
    have hq' : q ∈ localTable z X := by
      refine ⟨⟨hq,hw⟩,(euclid_tri q.1.2 p.1.2 z).trans ?_⟩
      rw [euclid_sym q.1.2]; linarith
    have hq'' := hk hq'
    exact ((decision (hr.sub hs).1 h.1).mp h.2) q hq''.1 he hq''.2
  · exact fun h => hk ⟨h,by linarith⟩

theorem agrees.snapshot (h : agrees z X Y) (hx : RegularRain (arena z) plane X)
    (hy : RegularRain (arena z) plane Y) (t) :
    Pocket.snapshot z t Y = Pocket.snapshot z t X := by
  ext p
  rw [Pocket.snapshot,Pocket.snapshot,before_mem hy,before_mem hx]
  exact and_congr_right fun hp => exists_congr fun s =>
    and_congr (h (p,s) hp) Iff.rfl

theorem agrees.through (h : agrees z X Y) (hx : RegularRain (arena z) plane X)
    (hy : RegularRain (arena z) plane Y) (t) :
    Pocket.through z t Y = Pocket.through z t X := by
  ext p
  rw [through_mem hy,through_mem hx]
  exact and_congr_right fun hp => exists_congr fun s =>
    and_congr_right fun _ => h (p,s) hp

theorem agrees.first (h : agrees z X Y) (hx : RegularRain (arena z) plane X)
    (hy : RegularRain (arena z) plane Y) (E) :
    firstTime z E Y = firstTime z E X := by
  unfold firstTime
  simp only [h.snapshot hx hy]

theorem agrees.final (h : agrees z X Y) (hx : RegularRain (arena z) plane X)
    (hy : RegularRain (arena z) plane Y) :
    seen (arena z) Y = seen (arena z) X := by
  ext p
  rw [seen_mem hy,seen_mem hx]
  exact and_congr_right fun hp => exists_congr fun s => h (p,s) hp

theorem local_exhaustion (z : Point) (hd : exhausts D) :
    ∀ᵐ ω ∂law plane, ∀ᶠ k in atTop,
      agrees z (raw ω) (raw (inWindow (D k) ω)) := by
  filter_upwards [regular (arena z) plane_meas,aligned (intensity plane)] with ω hr ha
  have hs := stable_ancestors hr.1 (branching plane_turns ha hr.2.2 (arena z))
    (D := D) (fun _ h => hd _ (hr.2.2 h).1)
  have he : ∀ᶠ k in atTop, localTable z (raw ω) ⊆
      winnersAt (arena z) (Saturation.select (D k) (raw ω)) := by
    simp only [subset_def]
    exact (localTable_finite hr).eventually_all.mpr fun p hp =>
      (hs p hp.1.1).mono fun i hi => ⟨hi.1,hi.2.mp hp.1.2⟩
  filter_upwards [he] with k hk
  rw [inWindow,raw_cut]
  exact agrees_of_keep hr inter_subset_left hk

/-- The spatial cutoff is eventually immaterial even for the terminal
readout. A single random cutoff works for all times at each fixed z. -/
theorem all_time_exhaustion (z : Point) (hd : exhausts D) :
    ∀ᵐ ω ∂law plane, ∀ᶠ k in atTop,
      let w := inWindow (D k) ω
      (∀ t, snapshot z t (raw w) = snapshot z t (raw ω) ∧
        through z t (raw w) = through z t (raw ω)) ∧
      seen (arena z) (raw w) = seen (arena z) (raw ω) ∧
      tau z w = tau z ω ∧ decisionAt z w = decisionAt z ω ∧
      materialTime z w = materialTime z ω := by
  filter_upwards [regular (arena z) plane_meas,local_exhaustion z hd] with ω hr he
  filter_upwards [he] with k hk
  have hs : raw (inWindow (D k) ω) ⊆ raw ω := (raw_cut _ _).subset.trans inter_subset_left
  have hw := hr.sub hs
  exact ⟨fun t => ⟨hk.snapshot hr hw t,hk.through hr hw t⟩,hk.final hr hw,
    hk.first hr hw _,hk.first hr hw _,hk.first hr hw _⟩

end RsaFormal.ForceFront.DiskDecision
