import SoftShelteringPoissonRain.Positive.Disks.Polar

/-! # A radial representation of the two geometric areas -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Round
open Disk Real

def axis (r : ℝ) : Pose := (0,(r,0))
def protrude (R r : ℝ) := extra 0 R (axis r)
def overlap (r : ℝ) := lens (axis 0) (axis r)

def carry (z : Point) (b : ℝ) (p : Pose) : Pose := (p.1,(RigidMotion2D.mk b z).apply p.2)

theorem carry_preserves (z b) : MeasurePreserving (carry z b) poseMeasure poseMeasure :=
  (MeasurePreserving.id orientMeasure).prod (RigidMotion2D.mk b z).measurePreserving

theorem carry_dist (z : Point) (b : ℝ) (p : Pose) (r : ℝ) :
    euclid (carry z b p).2 (orbit z r b) = euclid p.2 (axis r).2 := by
  have he : orbit z r b = (RigidMotion2D.mk b z).apply (axis r).2 := by
    ext <;> simp [orbit,axis,RigidMotion2D.apply] <;> ring
  rw [he,carry,euclid_rigid]

theorem carry_center (z : Point) (b : ℝ) (p : Pose) :
    euclid (carry z b p).2 z = euclid p.2 0 := by
  simpa [orbit,axis] using! carry_dist z b p 0

theorem protrude_eq (z : Point) (b θ R r : ℝ) :
    extra z R (θ,orbit z r b) = protrude R r := by
  have he : carry z b ⁻¹' wing z R (θ,orbit z r b) = wing 0 R (axis r) := by
    ext p
    simp only [wing,Set.mem_sdiff,mem_preimage,ball,mem_ofPred_eq,win,mem_prod,
      roundDisk,carry_dist,carry_center]
    rfl
  unfold protrude extra
  rw [measureReal_def,measureReal_def,← (carry_preserves z b).measure_preimage
    (wing_meas _ _ _).nullMeasurableSet,he]

theorem overlap_eq (p : Pose) (b θ r : ℝ) :
    lens p (θ,orbit p.2 r b) = overlap r := by
  have he : carry p.2 b ⁻¹' (ball p.2 1 ∩ ball (orbit p.2 r b) 1) =
      ball (axis 0).2 1 ∩ ball (axis r).2 1 := by
    ext q
    simp only [mem_preimage,ball,mem_ofPred_eq,mem_inter_iff,carry_dist,carry_center]
    rfl
  unfold overlap lens
  rw [measureReal_def,measureReal_def,← (carry_preserves p.2 b).measure_preimage
    ((ball_meas _ _).inter (ball_meas _ _)).nullMeasurableSet,he]

theorem variable_ball :
    MeasurableSet {z : Pose × Pose | z.2 ∈ ball z.1.2 1} := by
  let f := Complex.equivRealProdCLM.toHomeomorph.symm
  have hc : Continuous (fun z : Pose × Pose => euclid z.2.2 z.1.2) :=
    (f.continuous.comp continuous_snd.snd).dist (f.continuous.comp continuous_fst.snd)
  exact (plane_meas.preimage measurable_snd).inter (measurableSet_lt hc.measurable measurable_const)

theorem extra_meas (z R) : Measurable (extra z R) :=
  (measurable_measure_prodMk_left (ν := poseMeasure) (variable_ball.diff
    ((win_compact z R).measurableSet.preimage measurable_snd))).ennreal_toReal

theorem lens_meas (p) : Measurable (lens p) :=
  (measurable_measure_prodMk_left (ν := poseMeasure) (((ball_meas p.2 1).preimage
    measurable_snd).inter variable_ball)).ennreal_toReal

theorem rootPositive_meas (p : Pose) : Measurable (fun q =>
    ENNReal.ofReal (1 / U p q * (1 / (π - lens p q) - 1 / π))) := by
  have hu : Measurable (U p) := measurable_const.add (extra_meas _ _)
  exact ((measurable_const.div hu).mul
    ((measurable_const.div (measurable_const.sub (lens_meas _))).sub measurable_const)).ennreal_ofReal

theorem failV (z : Point) : (failQ z).V = win z (3/2) \ ball z (1/2) := by
  ext p
  simp only [failQ,miss,around,mem_inter_iff,Set.mem_sdiff,plane,mem_prod,win,mem_preimage,
    show (1:ℝ)/2+1=3/2 by norm_num,mem_univ,and_true]
  tauto

theorem shell_mem (z : Point) (a b : ℝ) (p : Pose) :
    p ∈ win z b \ ball z a ↔ p ∈ plane ∧ euclid p.2 z ∈ Icc a b := by
  constructor
  · rintro ⟨h,hh⟩
    exact ⟨⟨h.1,trivial⟩,le_of_not_gt (fun h' => hh ⟨⟨h.1,trivial⟩,h'⟩),h.2⟩
  · rintro ⟨hp,he,hf⟩
    exact ⟨⟨hp.1,hf⟩,fun h => he.not_gt h.2⟩

end Round

end RsaFormal.ForceFront.Positive
