import SoftShelteringPoissonRain.Rods.Contact

/-! # Unmarked unit intensity and arbitrary spacetime avoidance on the full line -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

def unmark (p : Atom) := (coord p,p.2)

def intensityLine := (volume : Measure ℝ).prod (volume.restrict (Ioi (0:ℝ)))

theorem unmark_pose :
    MeasurePreserving (fun p : Pose => p.2.1) (poseMeasure.restrict lane) volume := by
  have h₁ : IsProbabilityMeasure (orientMeasure.restrict (Icc 0 (2*π))) :=
    ⟨by rw [Measure.restrict_apply_univ,Disk.angle_mass]⟩
  have h₂ : IsProbabilityMeasure (volume.restrict (Ioo (0:ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioo]; simp⟩
  rw [lane,poseMeasure,← Measure.prod_restrict,Measure.volume_eq_prod,← Measure.prod_restrict,
    Measure.restrict_univ]
  exact measurePreserving_fst.comp measurePreserving_snd

theorem unit_intensity :
    MeasurePreserving unmark (base.restrict (space lane)) intensityLine := by
  have he : base.restrict (space lane) =
      (poseMeasure.restrict lane).prod (volume.restrict (Ioi (0:ℝ))) := by
    rw [base,intensity,Measure.restrict_restrict (show MeasurableSet (space lane) from
      lane_meas.preimage measurable_fst),Measure.prod_restrict]
    congr 1
    ext p
    simp [space]
  rw [he]
  exact unmark_pose.prod (MeasurePreserving.id _)

def traceLine (ω : Sample) := unmark '' (raw ω ∩ space lane)

theorem unit_avoidance (B : Set (ℝ × ℝ)) (hb : MeasurableSet B) (hf : intensityLine B ≠ ⊤) :
    storm {ω | Disjoint (traceLine ω) B} = ENNReal.ofReal (exp (-intensityLine.real B)) := by
  let D := unmark ⁻¹' B ∩ space lane
  have hm := hb.preimage unit_intensity.measurable
  have hd : MeasurableSet D := hm.inter (lane_meas.preimage measurable_fst)
  have he : base D = intensityLine B := by
    rw [← unit_intensity.measure_preimage hb.nullMeasurableSet,Measure.restrict_apply hm]
  have hi : IsFiniteMeasure (base.restrict D) := isFiniteMeasure_restrict.mpr (he.trans_ne hf)
  have hs : {ω | Disjoint (traceLine ω) B} = {ω | ∀ p ∈ raw ω, p ∉ D} := by
    ext ω
    simp only [mem_ofPred_eq,traceLine,disjoint_left]
    exact ⟨fun h p hp hh => h ⟨p,⟨hp,hh.2⟩,rfl⟩ hh.1,
      by rintro h _ ⟨p,⟨hp,hd⟩,rfl⟩ hb; exact h _ hp ⟨hb,hd⟩⟩
  rw [hs,Saturation.void_law base hd,measureReal_def,he,measureReal_def]

end RsaFormal.ForceFront.Rods
