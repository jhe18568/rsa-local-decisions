import BarrierSoundness.Contact
import DeadVoidPenalty
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

noncomputable section
open Set MeasureTheory Topology
open scoped ENNReal Real

namespace RsaFormal.SoftSheltering

/-- Pose coordinates with normalized angle and Lebesgue translation. -/
abbrev poseMeasure : Measure (ℝ × (ℝ × ℝ)) := orientMeasure.prod volume

def poseMotion (g : ℝ × (ℝ × ℝ)) : RigidMotion2D := ⟨g.1, g.2⟩

/-- The contact set is closed even when the angle coordinate ranges over all of ℝ. -/
theorem measurableSet_rootCollision {S : Set (ℝ × ℝ)} (hS : IsCompact S) :
    MeasurableSet {g : ℝ × (ℝ × ℝ) | g.2 ∈ excludedTranslates S g.1} := by
  have h := isOpen_avoidance (act := fun z : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) =>
    (poseMotion z.1).apply z.2) (by unfold poseMotion RigidMotion2D.apply; fun_prop) hS hS.isClosed
  exact h.isClosed_compl.measurableSet

theorem volume_cover_fiber (S : Set (ℝ × ℝ)) (x : ℝ × ℝ) (θ : ℝ) :
    volume {t | x ∈ (RigidMotion2D.mk θ t).apply '' S} = volume S := by
  rw [← (RigidMotion2D.mk (θ + Real.pi) x).volume_image S]
  congr 1
  ext t
  change (∃ s ∈ S, (RigidMotion2D.mk θ t).apply s = x) ↔ _
  apply exists_congr
  intro s
  apply and_congr_right
  intro _
  simp only [Prod.ext_iff, RigidMotion2D.apply, Real.cos_add_pi, Real.sin_add_pi]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

/-- The moving pose collides with the fixed identity pose. -/
def rootCollisionSet (S : Set (ℝ × ℝ)) : Set (ℝ × (ℝ × ℝ)) :=
  {g | g.2 ∈ excludedTranslates S g.1}

/-- The edge between the two moving poses is present. -/
def movingCollisionSet (S : Set (ℝ × ℝ)) : Set ((ℝ × (ℝ × ℝ)) × (ℝ × (ℝ × ℝ))) :=
  {p | ¬ rsaCompat S (poseMotion p.1) (poseMotion p.2)}

lemma rootCollision_meas {S : Set (ℝ × ℝ)} (hS : IsCompact S) :
    MeasurableSet (rootCollisionSet S) := measurableSet_rootCollision hS

lemma rootCollision_mass {S : Set (ℝ × ℝ)} (hS : IsCompact S) :
    poseMeasure (rootCollisionSet S) = avgExcludedArea S :=
  Measure.prod_apply (rootCollision_meas hS)

lemma rootCollision_finite {S : Set (ℝ × ℝ)} (hS : IsCompact S) :
    poseMeasure (rootCollisionSet S) ≠ ⊤ :=
  (rootCollision_mass hS ▸ avgExcludedArea_lt_top hS).ne

lemma orient_periodic_shift (f : ℝ → ℝ≥0∞) (hf : Function.Periodic f (2 * Real.pi))
    (d : ℝ) : (∫⁻ θ, f (θ + d) ∂orientMeasure) = ∫⁻ θ, f θ ∂orientMeasure := by
  let T := 2 * Real.pi
  have hT : 0 < T := by dsimp [T]; positivity
  have : VAddInvariantMeasure (AddSubgroup.zmultiples T) ℝ volume :=
    ⟨fun c s _ => measure_preimage_add _ _ _⟩
  unfold orientMeasure
  rw [lintegral_smul_measure, lintegral_smul_measure, ← restrict_Ioc_eq_restrict_Icc]
  congr 1
  change (∫⁻ θ in Ioc 0 T, f (θ + d)) = ∫⁻ θ in Ioc 0 T, f θ
  rw [(measurePreserving_add_right volume d).setLIntegral_comp_emb
    (Homeomorph.addRight d).measurableEmbedding]
  rw [Set.image_add_const_Ioc, zero_add, add_comm T d]
  simpa only [zero_add] using (isAddFundamentalDomain_Ioc hT d volume).setLIntegral_eq
    (isAddFundamentalDomain_Ioc hT 0 volume) f hf.map_vadd_zmultiples

abbrev PlanarPose := ℝ × (ℝ × ℝ)

/-- Coordinates of the second rigid pose in the frame of the first. -/
def relativePose (z : PlanarPose × PlanarPose) : PlanarPose :=
  (z.2.1 - z.1.1, (poseMotion z.1).inv.apply z.2.2)

lemma moving_preimage (S : Set (ℝ × ℝ)) :
    movingCollisionSet S = relativePose ⁻¹' rootCollisionSet S := by
  ext ⟨g,q⟩
  change (¬ Disjoint ((poseMotion g).apply '' S) ((poseMotion q).apply '' S)) ↔ _
  rw [disjoint_comm, RigidMotion2D.disjoint_image_iff_left_inv]
  simp [relativePose, rootCollisionSet, excludedTranslates, RigidMotion2D.comp, poseMotion,
    RigidMotion2D.inv, sub_eq_add_neg, add_comm]

lemma measurable_relativePose : Measurable relativePose := by
  unfold relativePose poseMotion RigidMotion2D.apply RigidMotion2D.inv
  fun_prop

/-- Periodic relative-pose events have the same mass in every translated and rotated frame. -/
lemma relative_fiber_mass {B : Set PlanarPose} (hm : MeasurableSet B)
    (hp : ∀ θ t, (θ + 2 * Real.pi, t) ∈ B ↔ (θ,t) ∈ B) (g : PlanarPose) :
    poseMeasure ((fun q => relativePose (g,q)) ⁻¹' B) = poseMeasure B := by
  have ms : MeasurableSet ((fun q => relativePose (g,q)) ⁻¹' B) :=
    (measurable_relativePose.comp (measurable_const.prodMk measurable_id)) hm
  rw [Measure.prod_apply ms,
    Measure.prod_apply hm]
  let f := fun θ : ℝ => volume (Prod.mk θ ⁻¹' B)
  have slices (θ : ℝ) : volume (Prod.mk θ ⁻¹' (fun q => relativePose (g,q)) ⁻¹' B) =
      f (θ + -g.1) := by
    change volume ((poseMotion g).inv.apply ⁻¹' (Prod.mk (θ - g.1) ⁻¹' B)) = _
    simpa only [f, sub_eq_add_neg] using (poseMotion g).inv.measurePreserving.measure_preimage_emb
      (poseMotion g).inv.toHomeomorph.measurableEmbedding (Prod.mk (θ - g.1) ⁻¹' B)
  simp_rw [slices]
  change (∫⁻ θ, f (θ + -g.1) ∂orientMeasure) = ∫⁻ θ, f θ ∂orientMeasure
  have periodic : Function.Periodic f (2 * Real.pi) := fun θ =>
    congrArg volume (Set.ext (hp θ))
  exact orient_periodic_shift f periodic (-g.1)

lemma root_period (S : Set (ℝ × ℝ)) (θ : ℝ) (t : ℝ × ℝ) :
    (θ + 2 * Real.pi, t) ∈ rootCollisionSet S ↔ (θ,t) ∈ rootCollisionSet S := by
  have e : (RigidMotion2D.mk (θ + 2 * Real.pi) t).apply = (RigidMotion2D.mk θ t).apply := by
    funext p
    simp [RigidMotion2D.apply]
  simp [rootCollisionSet, excludedTranslates, e]

lemma rootCollision_mono {S T : Set (ℝ × ℝ)} (h : S ⊆ T) :
    rootCollisionSet S ⊆ rootCollisionSet T := fun _ hc hd =>
  hc (hd.mono (image_mono h) h)

end RsaFormal.SoftSheltering
