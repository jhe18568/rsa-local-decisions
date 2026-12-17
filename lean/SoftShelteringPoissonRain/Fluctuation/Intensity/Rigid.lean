import SoftShelteringPoissonRain.Fluctuation.Intensity.Stationary

/-! # Rotating the true rain and its conflict domain with a wrapped angle -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Real
namespace Motion

private abbrev Turn := AddCircle (2*π)
private instance : Fact (0 < 2*π) := ⟨Real.two_pi_pos⟩

/-- The normalized chart used throughout is [0,2π]. For the map take
the representative in (0,2π], which avoids making any tie at zero. -/
def roll (a : ℝ) := (AddCircle.equivIoc (2*π) 0 (a : Turn)).val

theorem roll_preserves (d : ℝ) :
    MeasurePreserving (fun a => roll (d+a)) orientMeasure orientMeasure := by
  have h : MeasurePreserving (fun a => roll (d+a))
      (volume.restrict (Ioc 0 (0+2*π))) (volume.restrict (Ioc 0 (0+2*π))) :=
    (measurePreserving_subtype_coe measurableSet_Ioc).comp
      ((AddCircle.measurePreserving_equivIoc (2*π)).comp
        ((measurePreserving_add_left (volume : Measure Turn) (d : Turn)).comp
          (AddCircle.measurePreserving_mk (2*π) 0)))
  have he := h.map_eq
  simp only [zero_add,Measure.restrict_congr_set Ioc_ae_eq_Icc] at he
  exact ⟨h.measurable,by rw [orientMeasure,Measure.map_smul _ h.measurable.aemeasurable,he]⟩

theorem roll_period (a : ℝ) : Real.cos (roll a) = Real.cos a ∧ Real.sin (roll a) = Real.sin a := by
  have h : (roll a : Turn) = (a : Turn) := AddCircle.coe_equivIoc
  obtain ⟨i,hi⟩ := QuotientAddGroup.eq_iff_sub_mem.mp h
  change i • (2*π) = roll a - a at hi
  rw [show roll a = a+i • (2*π) by rw [hi]; ring]
  exact ⟨Real.cos_periodic.zsmul i a,Real.sin_periodic.zsmul i a⟩

def act (g : RigidMotion2D) (p : Pose) : Pose := (roll (g.θ+p.1),g.apply p.2)

theorem act_plane (g : RigidMotion2D) (p : Pose) : act g p ∈ plane := by
  have h : roll (g.θ+p.1) ∈ Ioc 0 (0+2*π) := (AddCircle.equivIoc _ _ _).property
  rw [zero_add] at h
  exact ⟨⟨h.1.le,h.2⟩,trivial⟩

theorem act_preserves (g : RigidMotion2D) : MeasurePreserving (act g) poseMeasure poseMeasure :=
  (roll_preserves g.θ).prod g.measurePreserving

theorem acts (g : RigidMotion2D) (p : Pose) :
    (poseMotion (act g p)).apply = g.apply ∘ (poseMotion p).apply := by
  funext y
  rw [Function.comp_apply,← RigidMotion2D.apply_comp]
  obtain ⟨hc,hs⟩ := roll_period (g.θ+p.1)
  simp only [act,poseMotion,RigidMotion2D.comp,RigidMotion2D.apply,hc,hs]

theorem collision (S : Scene) (g : RigidMotion2D) (p q : Pose) :
    S.collide (act g p) (act g q) ↔ S.collide p q := by
  simp only [Scene.collide,Scene.material,acts,image_comp,disjoint_image_iff g.injective]

theorem at_root (S : Scene) (p q : Pose) :
    S.collide (act (poseMotion p) q) p ↔ S.collide q 0 := by
  have h : (poseMotion (0:Pose)).apply = id := by
    ext <;> simp [poseMotion,RigidMotion2D.apply]
  simp only [Scene.collide,Scene.material,acts,image_comp,h,image_id]
  exact not_congr (disjoint_image_iff (poseMotion p).injective)

end Motion

def exclusion (S : Scene) (p : Pose) := plane ∩ ban S p

theorem exclusion_meas (S : Scene) (p) : MeasurableSet (exclusion S p) :=
  plane_meas.inter (ban_meas S _)

theorem exclusion_prob (S : Scene) (p : Pose) (T) :
    storm (hitEvent S plane (exclusion S p) T)ᶜ = storm (hitEvent S plane (exclusion S 0) T)ᶜ := by
  have he := invariant_hit (Motion.act_preserves (poseMotion p))
    (fun q _ => Motion.act_plane _ q) (Motion.collision S _) (exclusion_meas S p)
    (C := exclusion S 0) (fun q hq =>
      and_congr (iff_of_true (Motion.act_plane _ _) hq) (Motion.at_root S p q)) T
  rw [measure_compl (event_meas S plane_meas (exclusion_meas S p) T) (measure_ne_top _ _),
    measure_compl (event_meas S plane_meas (exclusion_meas S 0) T) (measure_ne_top _ _),he]

end RsaFormal.ForceFront.Fluctuation
