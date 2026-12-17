import SoftShelteringPoissonRain.Local.Estimate

/-! # Uniform conflict ceiling and coverage of a specified point -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Local
open Window

variable {S : Scene}

open Midpoint SoftSheltering
variable {H : Set Point} {h E s : ℝ} {l : Cells}

/-- All poses whose transformed H contains z, before restricting to Ω. -/
def fiber (H : Set Point) (z : Point) := {p : Pose | z ∈ (poseMotion p).apply '' H}

theorem in_fiber (H : Set Point) (p : Pose) (z : Point) :
    p ∈ fiber H z ↔ (poseMotion p).inv.apply z ∈ H := by
  constructor
  · rintro ⟨q,hq,rfl⟩
    simpa using hq
  · exact fun h => ⟨_,h,(poseMotion p).apply_apply_inv z⟩

theorem fiber_joint (hH : MeasurableSet H) :
    MeasurableSet {r : Point × Pose | r.2 ∈ fiber H r.1} := by
  simp only [in_fiber]
  have hm : Continuous (fun r : Point × Pose => (poseMotion r.2).inv.apply r.1) := by
    unfold poseMotion RigidMotion2D.inv RigidMotion2D.apply
    fun_prop
  exact hH.preimage hm.measurable

theorem fiber_meas (hH : MeasurableSet H) (z : Point) : MeasurableSet (fiber H z) := by
  have hm := (fiber_joint hH).preimage (measurable_prodMk_left (x := z))
  exact hm

/-- Normalising the angle measure is essential in this exact identity. -/
theorem fiber_mass (hH : MeasurableSet H) (z : Point) : poseMeasure (fiber H z) = volume H := by
  rw [Measure.prod_apply (fiber_meas hH z)]
  change (∫⁻ θ, volume {t | z ∈ (RigidMotion2D.mk θ t).apply '' H} ∂orientMeasure) = _
  simp_rw [volume_cover_fiber]
  simp

/-- A ceiling that depends only on the shape and uses actual open
interior conflict, even if the boundary has positive area. -/
def shapeE (K : Set Point) := poseMeasure.real (rootCollisionSet (interior K))

theorem root_open (S : Scene) : MeasurableSet (rootCollisionSet (interior S.K)) := by
  have he : rootCollisionSet (interior S.K) = ban S (0,(0,0)) := by
    ext q
    change (¬Disjoint ((poseMotion q).apply '' interior S.K) (interior S.K)) ↔
      ¬Disjoint ((poseMotion q).apply '' interior S.K)
        (RigidMotion2D.id.apply '' interior S.K)
    simp
  rw [he]
  exact ban_meas S _

theorem shapeE_finite (S : Scene) :
    poseMeasure (rootCollisionSet (interior S.K)) ≠ ⊤ :=
  ((measure_mono (rootCollision_mono interior_subset)).trans_lt
    (lt_top_iff_ne_top.mpr (rootCollision_finite S.compact))).ne

theorem shape_ceiling (S : Scene) : Ceiling S (shapeE S.K) := by
  have hb (p : Pose) : poseMeasure (ban S p) =
      poseMeasure (rootCollisionSet (interior S.K)) := by
    have he : ban S p = Prod.mk p ⁻¹' movingCollisionSet (interior S.K) := by
      ext q
      exact ⟨sym S,sym S⟩
    rw [he,moving_preimage]
    exact relative_fiber_mass (root_open S) (root_period _) p
  constructor
  · obtain ⟨z,hz⟩ := S.solid
    have hi : fiber (interior S.K) z ⊆ rootCollisionSet (interior S.K) :=
      fun _ h => not_disjoint_iff.mpr ⟨z,h,hz⟩
    have hm := measure_mono (μ := poseMeasure) hi
    rw [fiber_mass isOpen_interior.measurableSet] at hm
    exact ENNReal.toReal_pos ((isOpen_interior.measure_pos volume S.solid).trans_le hm).ne'
      (shapeE_finite S)
  · intro p _
    change (poseMeasure.restrict S.F).real (ban S p) ≤
      (poseMeasure (rootCollisionSet (interior S.K))).toReal
    rw [measureReal_restrict_apply (ban_meas S p),Measure.real,← hb p]
    exact ENNReal.toReal_mono ((hb p).trans_ne (shapeE_finite S)) (measure_mono inter_subset_left)

def single (H : Set Point) (z : Point) (p : Pose) : ℝ := (fiber H z).indicator 1 p

def covered (H : Set Point) (Y : State) := ⋃ p ∈ Y, (poseMotion p).apply '' H

def atPoint (H : Set Point) (z : Point) (Y : State) : ℝ := (covered H Y).indicator 1 z

theorem single_env (hH : MeasurableSet H) (z : Point) : Envelope (single H z) :=
  (Envelope.const zero_le_one).indicator (fiber_meas hH z)

theorem single_mass (S : Scene) (hH : MeasurableSet H) (hf : volume H ≠ ⊤) (z : Point) :
    mass S (single H z) ≤ volume.real H := by
  unfold mass single
  rw [integral_indicator_one (fiber_meas hH z)]
  change (poseMeasure.restrict S.F).real (fiber H z) ≤ volume.real H
  rw [measureReal_restrict_apply (fiber_meas hH z),Measure.real,Measure.real,← fiber_mass hH z]
  exact ENNReal.toReal_mono ((fiber_mass hH z).trans_ne hf) (measure_mono inter_subset_left)

theorem covered_joint (hH : MeasurableSet H) :
    MeasurableSet {z : Point × CloudP | z.1 ∈ covered H (cfg z.2)} := by
  apply measurable_cloud_sections
  intro n
  change MeasurableSet {z : Point × (Fin n → Pose) | z.1 ∈ covered H (cfg ⟨n,z.2⟩)}
  have he (z : Point × (Fin n → Pose)) :
      z.1 ∈ covered H (cfg ⟨n,z.2⟩) ↔ ∃ i, z.2 i ∈ fiber H z.1 := by
    simp [covered,cfg_mem,fiber]
  simp only [he]
  exact (Measurable.exists fun i => (fiber_joint hH).mem.comp
    (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).setOf

theorem point_meas (hH : MeasurableSet H) :
    Measurable fun z : Point × CloudP => atPoint H z.1 (cfg z.2) :=
  Measurable.ite (covered_joint hH) measurable_const measurable_const

theorem point_bounds (H : Set Point) (z : Point) (Y : State) : atPoint H z Y ∈ Icc 0 1 := by
  unfold atPoint
  by_cases he : z ∈ covered H Y <;> simp [indicator,he]

theorem point_regular (hH : MeasurableSet H) (z : Point) : Regular (atPoint H z) := by
  have hm := (point_meas hH).comp (measurable_prodMk_left (x := z))
  exact ⟨hm,1,fun Y => (abs_of_nonneg (point_bounds H z Y).1).trans_le (point_bounds H z Y).2⟩

theorem point_change (H : Set Point) (z : Point) (Y : State) (p : Pose) :
    |inc (atPoint H z) Y p| ≤ single H z p := by
  have he : z ∈ covered H (insert p Y) ↔ p ∈ fiber H z ∨ z ∈ covered H Y := by
    simp [covered,fiber]
  unfold inc atPoint single
  by_cases hp : p ∈ fiber H z <;> by_cases hz : z ∈ covered H Y <;>
    simp [indicator,he,hp,hz]

/-- On legal configurations the point indicator is exactly the sum of
single-body indicators for interiors. Boundary contact is allowed. -/
theorem point_sum (S : Scene) (z : Point) {Y} (hy : Legal S Y) :
    atPoint (interior S.K) z Y = ∑ p ∈ Y, single (interior S.K) z p := by
  by_cases hz : z ∈ covered (interior S.K) Y
  · rw [atPoint,indicator_of_mem hz,Pi.one_apply]
    obtain ⟨p,hp,h⟩ := mem_iUnion₂.mp hz
    rw [Finset.sum_eq_single_of_mem p hp]
    · exact (indicator_of_mem (show p ∈ fiber (interior S.K) z from h) (1 : Pose → ℝ)).symm
    · intro q hq hn
      exact indicator_of_notMem (show q ∉ fiber (interior S.K) z from fun h' =>
        hy.2 q hq p hp hn (not_disjoint_iff.mpr ⟨z,h',h⟩)) _
  · rw [atPoint,indicator_of_notMem hz]
    exact (Finset.sum_eq_zero fun p hp => indicator_of_notMem
      (show p ∉ fiber (interior S.K) z from fun h => hz (mem_iUnion₂.mpr ⟨p,hp,h⟩)) _).symm

theorem allowance_mono (hE : 0 < E) (ht : 0 ≤ s) {m m' : ℝ} (hle : m ≤ m') :
    allowance E h s m ≤ allowance E h s m' := by
  have he := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (show 0 ≤ 2*E*s by positivity))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle hE.le) (by norm_num))
    (sq_nonneg _)) he

/-- For a fixed point, any measurable part of the body has its own
area bound. In particular H may be K or its interior. -/
theorem point_cover (hl : Mesh h 0 S.T l) (hE : Ceiling S E)
    (hk : E*h ≤ 1/4) (hs : 5*(E*h)*(Real.exp (E*S.T)-1) < 1)
    (hH : MeasurableSet H) (hf : volume H ≠ ⊤) (z : Point) :
    |approx S l (atPoint H z) - P S (atPoint H z)| ≤ allowance E h S.T (volume.real H) :=
  (local_midpoint hl hE hk hs (point_regular hH z) (single_env hH z)
    (fun Y _ p _ => point_change _ _ Y p)).trans
      (allowance_mono hE.1 S.pos.le (single_mass S hH hf z))

end RsaFormal.ForceFront.Local
