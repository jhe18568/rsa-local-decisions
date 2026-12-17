import SoftShelteringPoissonRain.Front.Field
import SoftShelteringTheory.Collisions

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace RsaFormal.ForceFront

open SoftSheltering

abbrev Point := ℝ × ℝ
abbrev Pose := ℝ × Point

/-- Input data only. The pose domain may have zero volume. -/
structure Scene where
  K : Set Point
  compact : IsCompact K
  solid : (interior K).Nonempty
  F : Set Pose
  borel : MeasurableSet F
  bounded : Bornology.IsBounded F
  T : ℝ
  pos : 0 < T

namespace Scene
variable (S : Scene)

def material (p : Pose) := (poseMotion p).apply '' interior S.K

theorem material_eq (p : Pose) : S.material p = interior ((poseMotion p).apply '' S.K) :=
  (poseMotion p).toHomeomorph.image_interior S.K

def collide (p q : Pose) : Prop := ¬ Disjoint (S.material p) (S.material q)

theorem material_iff (p : Pose) (z : Point) :
    z ∈ S.material p ↔ (poseMotion p).inv.apply z ∈ interior S.K := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    simpa using hw
  · exact fun h => ⟨_,h,(poseMotion p).apply_apply_inv z⟩

theorem open_collision : IsOpen {r : Pose × Pose | S.collide r.1 r.2} := by
  have he : {r : Pose × Pose | S.collide r.1 r.2} =
      ⋃ z : Point, {r : Pose × Pose | (poseMotion r.1).inv.apply z ∈ interior S.K} ∩
        {r | (poseMotion r.2).inv.apply z ∈ interior S.K} := by
    ext r
    simp [collide, Set.not_disjoint_iff,material_iff]
  rw [he]
  apply isOpen_iUnion
  intro z
  have hc : Continuous (fun p : Pose => (poseMotion p).inv.apply z) := by
    unfold poseMotion RigidMotion2D.inv RigidMotion2D.apply
    fun_prop
  exact (isOpen_interior.preimage (hc.comp continuous_fst)).inter
    (isOpen_interior.preimage (hc.comp continuous_snd))

def collision : Collision Pose where
  hit := S.collide
  symm := fun h hd => h hd.symm
  meas := S.open_collision.measurableSet

def projectX (θ : ℝ) (z : Point) := Real.cos θ * z.1 - Real.sin θ * z.2

theorem projectX_continuous : Continuous (Function.uncurry projectX) := by
  unfold Function.uncurry projectX
  fun_prop

def lo (θ : ℝ) := sInf (projectX θ '' S.K)
def hi (θ : ℝ) := sSup (projectX θ '' S.K)

theorem lo_continuous : Continuous S.lo :=
  S.compact.continuous_sInf (f := projectX) projectX_continuous

theorem hi_continuous : Continuous S.hi :=
  S.compact.continuous_sSup (f := projectX) projectX_continuous

def edge (s : ℝ → ℝ) (p : Pose) := p.2.1 + s p.1

theorem edge_continuous {s : ℝ → ℝ} (hs : Continuous s) : Continuous (edge s) :=
  continuous_snd.fst.add (hs.comp continuous_fst)

theorem projection_compact (θ : ℝ) : IsCompact (projectX θ '' S.K) :=
  S.compact.image (by unfold projectX; fun_prop)

theorem edge_bounds (p : Pose) {z : Point} (hz : z ∈ (poseMotion p).apply '' S.K) :
    edge S.lo p ≤ z.1 ∧ z.1 ≤ edge S.hi p := by
  obtain ⟨a,ha,rfl⟩ := hz
  have hm : projectX p.1 a ∈ projectX p.1 '' S.K := ⟨a,ha,rfl⟩
  have he : ((poseMotion p).apply a).1 = p.2.1 + projectX p.1 a := add_comm _ _
  rw [he]
  exact ⟨add_le_add_right (csInf_le (S.projection_compact p.1).bddBelow hm) _,
    add_le_add_right (le_csSup (S.projection_compact p.1).bddAbove hm) _⟩

theorem edges_ordered (p : Pose) : edge S.lo p ≤ edge S.hi p := by
  obtain ⟨a,ha⟩ := S.solid
  have h := S.edge_bounds p (mem_image_of_mem _ (interior_subset ha))
  exact h.1.trans h.2

/-- Two supports touching is insufficient. Project an open neighbourhood
of the common material point to get a strict inequality. -/
theorem overlap {p q : Pose} (h : S.collide p q) : edge S.lo p < edge S.hi q := by
  obtain ⟨z,hp,hq⟩ := not_disjoint_iff.mp h
  rw [S.material_eq] at hp hq
  have ho := isOpenMap_fst _ (isOpen_interior (s := (poseMotion p).apply '' S.K))
  obtain ⟨l,u,⟨hl,hu⟩,hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (ho.mem_nhds (mem_image_of_mem Prod.fst hp))
  obtain ⟨w,hw,hw'⟩ := exists_between hl
  obtain ⟨v,hv,he⟩ := hlu (show w ∈ Ioo l u from ⟨hw,hw'.trans hu⟩)
  exact ((S.edge_bounds p (interior_subset hv)).1.trans_eq he).trans_lt
    (hw'.trans_le (S.edge_bounds q (interior_subset hq)).2)

def window : Window Pose where
  μ := poseMeasure.restrict S.F
  finite := ⟨by rw [Measure.restrict_apply_univ]; exact S.bounded.measure_lt_top⟩
  T := S.T
  pos := S.pos
  C := S.collision
  left := edge S.lo
  right := edge S.hi
  ml := (edge_continuous S.lo_continuous).measurable
  mr := (edge_continuous S.hi_continuous).measurable
  order := S.edges_ordered
  overlap := S.overlap

/-- Finite cuts before activation and after every right endpoint exist. -/
theorem sweep_limits : ∃ x y : ℝ, x ≤ y ∧ ∀ p ∈ S.F,
    x ≤ S.window.left p ∧ S.window.right p < y := by
  have h := S.bounded.isCompact_closure
  obtain ⟨x,hx⟩ := (h.image (edge_continuous S.lo_continuous)).bddBelow
  obtain ⟨y,hy⟩ := (h.image (edge_continuous S.hi_continuous)).bddAbove
  refine ⟨x,max x (y+1),le_max_left _ _,fun p hp => ⟨?_,?_⟩⟩
  · exact hx (mem_image_of_mem _ (subset_closure hp))
  · exact lt_of_le_of_lt (hy (mem_image_of_mem _ (subset_closure hp)))
      ((lt_add_one _).trans_le (le_max_right _ _))

end Scene
end RsaFormal.ForceFront
