import SoftShelteringPoissonRain.DiskDecision.Binary

/-! # Erasing the auxiliary angle of every proposal in the disk process -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


abbrev Drop := Point × ℝ

def eraseAngle (a : Atom) : Drop := (a.1.2,a.2)
def liftCenter (p : Drop) : Atom := ((0,p.1),p.2)
def zeroAngle (a : Atom) := liftCenter (eraseAngle a)
def planeTrace (X : Sky) := eraseAngle '' X

def planarIntensity := (volume : Measure Point).prod (volume.restrict (Ioi (0:ℝ)))

theorem project_pose :
    MeasurePreserving (fun x : Pose => x.2) (poseMeasure.restrict plane) volume := by
  have : IsProbabilityMeasure (orientMeasure.restrict (Icc 0 (2*π))) :=
    ⟨by rw [Measure.restrict_apply_univ,Disk.angle_mass]⟩
  rw [plane,poseMeasure,← Measure.prod_restrict,Measure.restrict_univ]
  exact measurePreserving_snd

theorem planar_intensity : MeasurePreserving eraseAngle (intensity plane) planarIntensity := by
  rw [intensity,ambient,← Measure.prod_restrict]
  exact project_pose.prod (MeasurePreserving.id _)

theorem planar_avoidance (B : Set Drop) (hm : MeasurableSet B) (hf : planarIntensity B ≠ ⊤) :
    law plane {ω | Disjoint (planeTrace (raw ω)) B} =
      ENNReal.ofReal (exp (-planarIntensity.real B)) := by
  have hb := hm.preimage planar_intensity.measurable
  have he := planar_intensity.measure_preimage hm.nullMeasurableSet
  have : IsFiniteMeasure ((intensity plane).restrict (eraseAngle ⁻¹' B)) :=
    isFiniteMeasure_restrict.mpr (he.trans_ne hf)
  have hs : {ω | Disjoint (planeTrace (raw ω)) B} =
      {ω | ∀ p ∈ raw ω, p ∉ eraseAngle ⁻¹' B} := by
    ext ω
    exact ⟨fun h p hp h' => disjoint_left.mp h (mem_image_of_mem _ hp) h',
      fun h => disjoint_left.mpr (by rintro _ ⟨p,hp,rfl⟩ h'; exact h p hp h')⟩
  rw [hs,law,Saturation.void_law (intensity plane) hb,measureReal_def,he,measureReal_def]

variable {z : Point} {X : Sky} {p q : Atom}

theorem erase_injective (h : Distinct X) : InjOn eraseAngle X :=
  fun _ hp _ hq he => h hp hq (congrArg (fun u : Drop => u.2) he)

theorem zero_pred (z p q) :
    pred (arena z) (zeroAngle p) (zeroAngle q) ↔ pred (arena z) p q := by
  simp only [pred,Disk.collision (S := arena z) rfl]
  rfl

theorem zero_chain (z X n p) :
    chain (arena z) (zeroAngle '' X) n (zeroAngle p) ↔ chain (arena z) X n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [chain,chain]
    constructor
    · rintro ⟨_,⟨q,hq,rfl⟩,he,hh⟩
      exact ⟨q,hq,(zero_pred _ _ _).mp he,(ih q).mp hh⟩
    · rintro ⟨q,hq,he,hh⟩
      exact ⟨_,mem_image_of_mem _ hq,(zero_pred _ _ _).mpr he,(ih q).mpr hh⟩

theorem planar_causal (z) :
    ∀ᵐ ω ∂law plane, Causal (arena z) (liftCenter '' planeTrace (raw ω)) := by
  filter_upwards [causal (arena z) plane_meas] with ω hr
  rw [show liftCenter '' planeTrace (raw ω) = zeroAngle '' raw ω from image_image _ _ _]
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨n,hn⟩ := hr _ hp
  exact ⟨n,fun h => hn ((zero_chain _ _ _ _).mp h)⟩

theorem zero_winners (z X) :
    winnersAt (arena z) (zeroAngle '' X) = zeroAngle '' winnersAt (arena z) X :=
  Positive.mapped_winners (zero_pred z) X

/-- The unmarked process is evaluated by assigning the same irrelevant
angle to every center. The resulting center-time pairs are identical. -/
def acceptedTrace (z : Point) (D : Set Drop) :=
  planeTrace (winnersAt (arena z) (liftCenter '' D))

theorem erase_winners (z X) :
    acceptedTrace z (planeTrace X) = planeTrace (winnersAt (arena z) X) := by
  have he : liftCenter '' planeTrace X = zeroAngle '' X := image_image _ _ _
  rw [acceptedTrace,he,zero_winners,planeTrace,image_image]
  rfl

theorem planar_rule (hr : RegularRain (arena z) plane X) {u : Drop} (hu : u ∈ planeTrace X) :
    u ∈ acceptedTrace z (planeTrace X) ↔
      ∀ v ∈ acceptedTrace z (planeTrace X), v.2 < u.2 → 1 ≤ euclid u.1 v.1 := by
  rw [erase_winners]
  obtain ⟨p,hp,rfl⟩ := hu
  constructor
  · rintro ⟨q,hq,he⟩ _ ⟨a,ha,rfl⟩ ht
    obtain rfl := erase_injective hr.2.1 hq.1 hp he
    exact le_of_not_gt fun hc => (decision hr.1 hq.1).mp hq.2 a ha.1
      ⟨ht,(Disk.collision rfl _ _).mpr hc⟩ ha.2
  · refine fun h => ⟨p,⟨hp,(decision hr.1 hp).mpr ?_⟩,rfl⟩
    intro q hq he hc
    exact (h _ ⟨q,⟨hq,hc⟩,rfl⟩ he.1).not_gt ((Disk.collision rfl _ _).mp he.2)

theorem planar_hit (z : Point) :
    ∀ᵐ ω ∂law plane, ∀ t : ℝ, 0 ≤ t →
      (ENNReal.ofReal t < tau z ω ↔
        ¬ ∃ p ∈ acceptedTrace z (planeTrace (raw ω)), euclid p.1 z < 1/2 ∧ p.2 ≤ t) := by
  filter_upwards [hit_time_rule z] with ω h
  intro t ht
  rw [h t ht,erase_winners]
  apply not_congr
  exact ⟨fun ⟨p,hp,hd,hm⟩ => ⟨_,mem_image_of_mem _ hp,hd,hm⟩,
    by rintro ⟨_,⟨p,hp,rfl⟩,hd,hm⟩; exact ⟨p,hp,hd,hm⟩⟩

end RsaFormal.ForceFront.DiskDecision
