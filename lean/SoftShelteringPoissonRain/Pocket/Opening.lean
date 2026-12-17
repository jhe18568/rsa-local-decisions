import SoftShelteringPoissonRain.Pocket.Divergence

/-! # Recovering either protected opening measurably from the accepted poses -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {z : Point} {t T : ℝ} {a : Box} {Y : State} {cross : Bool}

/-- The radius 2/3 around z contains the opening in both cases. Other
points of that ball fall in the excluded annulus around the circumcenter. -/
def freeNear (z : Point) (Y : State) := ball z (2/3) ∩ free (arena z) Y

theorem recover_hole (h : Fits z a) (hl : Legal (arena z) Y)
    (hi : present a Y) (hw : waiting a Y) : freeNear z Y = hole a := by
  ext p
  constructor
  · intro hp
    apply h.1.local hp.1.1 (avoids hp.2 hi)
    have hh := euclid_tri p.2 z (origin a)
    rw [euclid_sym z _] at hh
    linarith [hp.1.2,h.close]
  · intro hp
    exact ⟨⟨hp.1.1,(euclid_tri p.2 (origin a) z).trans_lt
      (by linarith [h.close,h.1.small.2,hp.1.2])⟩,unblocked h hl hi hw hp⟩

def openRate (z : Point) (x : Sample) := poseMeasure.real (freeNear z (seen (arena z) (raw x)))

theorem openRate_meas (z) : Measurable (openRate z) := by
  have hm : MeasurableSet {p : CloudP × Pose | p.2 ∈ freeNear z (cfg p.1)} :=
    ((ball_meas _ _).preimage measurable_snd).inter (free_joint _)
  exact read_meas (arena z) (f := fun Y => poseMeasure.real (freeNear z Y))
    (measurable_measure_prodMk_left hm (ν := poseMeasure)).ennreal_toReal

def clock (z : Point) (cross : Bool) := if cross then decisionAt z else tau z

def survives (z : Point) (cross : Bool) (T : ℝ) (X : Sky) :=
  if cross then snapshot z T X ∈ (query z).A else snapshot z T X ∉ (query z).I

theorem clock_meas (z cross) : Measurable (clock z cross) := by
  cases cross
  · exact tau_meas z
  · exact decision_meas z

theorem survives_meas (z cross T) : MeasurableSet {ω | survives z cross T (raw ω)} := by
  cases cross
  · exact (snapshot_meas z _ (query z).I_meas).compl
  · exact pending_meas z T

theorem clock_survives (z cross) (hT : 0 ≤ T) :
    {ω | ENNReal.ofReal T < clock z cross ω} =ᵐ[law plane] {ω | survives z cross T (raw ω)} := by
  cases cross
  · exact tau_event z hT
  · exact decision_event z hT

theorem survive_iff {a : Box} {X Y : Sky}
    (ha : Fits z a) (hc : origin a ∈ region z cross (gap a))
    (hr : RegularRain (arena z) plane (X ∪ Y)) (ho : Ordered t X Y)
    (hi : present a (seen (arena z) X)) (hw : waiting a (seen (arena z) X)) (hT : t ≤ T) :
    survives z cross T (X ∪ Y) ↔ quiet a T Y := by
  cases cross
  · exact (center_first ha hc hr ho hi hw hT).symm
  · exact (cross_first ha hc hr ho hi hw hT).symm

end RsaFormal.ForceFront.Pocket
