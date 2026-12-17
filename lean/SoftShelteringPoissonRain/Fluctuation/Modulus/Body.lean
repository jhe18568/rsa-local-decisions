import SoftShelteringPoissonRain.Fluctuation.Modulus.Difference

/-! # Moving the pose-domain symmetric difference into material coordinates -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open scoped symmDiff
open Real
namespace Variation

def spin (θ : ℝ) (v : Point) := (RigidMotion2D.mk (-θ) 0).apply v

def anchored (x : Point) (p : Pose) : Pose :=
  (p.1,(RigidMotion2D.mk (p.1+π) x).apply p.2)

def mark (D : Set Point) := D.indicator (1 : Point → ℝ)

def delta (f : Point → ℝ) (v x : Point) := |f (x+v) - f x|

def distance (f : Point → ℝ) (v : Point) := ∫ x, delta f v x

theorem anchored_preserving (x : Point) : MeasurePreserving (anchored x) poseMeasure poseMeasure := by
  refine (MeasurePreserving.id orientMeasure).skew_product
    (g := fun θ v => (RigidMotion2D.mk (θ+π) x).apply v) ?_
    (Eventually.of_forall fun θ => (RigidMotion2D.mk (θ+π) x).measurePreserving.map_eq)
  unfold Function.uncurry RigidMotion2D.apply
  fun_prop

theorem anchor_identity (x y : Point) (p : Pose) :
    (poseMotion (anchored x p)).inv.apply y = p.2 + spin p.1 (y-x) := by
  ext <;> simp only [anchored,poseMotion,RigidMotion2D.apply,RigidMotion2D.inv,
    cos_add_pi,sin_add_pi,cos_neg,sin_neg,spin,Prod.fst_zero,Prod.snd_zero,Prod.fst_add,
    Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
  · linear_combination p.2.1 * sin_sq_add_cos_sq p.1
  · linear_combination p.2.2 * sin_sq_add_cos_sq p.1

theorem change_set (D : Set Point) (x y : Point) (p : Pose) :
    ((fiber D x ∆ fiber D y).indicator (1 : Pose → ℝ)) (anchored x p) =
      delta (mark D) (spin p.1 (y-x)) p.2 := by
  have he : (poseMotion (anchored x p)).inv.apply x = p.2 := by
    rw [anchor_identity]; simp [spin,RigidMotion2D.apply]
  simp only [indicator,Set.mem_symmDiff,in_fiber,he,anchor_identity,delta,mark,Pi.one_apply]
  split_ifs <;> norm_num
  all_goals tauto

theorem transformed_int (S : Scene) (x y : Point) :
    Integrable (fun p : Pose => delta (mark (interior S.K)) (spin p.1 (y-x)) p.2) poseMeasure := by
  let D := interior S.K
  have hf : poseMeasure (fiber D x ∆ fiber D y) ≠ ∞ :=
    measure_ne_top_of_subset symmDiff_subset_union (measure_union_ne_top
      ((fiber_mass isOpen_interior.measurableSet _).trans_ne (interior_finite S))
      ((fiber_mass isOpen_interior.measurableSet _).trans_ne (interior_finite S)))
  have hm := (fiber_meas (H := D) isOpen_interior.measurableSet x).symmDiff
    (fiber_meas (H := D) isOpen_interior.measurableSet y)
  simp_rw [← change_set]
  exact (anchored_preserving x).integrable_comp_of_integrable
    ((integrableOn_const (C := (1:ℝ)) hf).integrable_indicator hm)

theorem profile_int (S : Scene) (x y : Point) :
    Integrable (fun θ => distance (mark (interior S.K)) (spin θ (y-x))) orientMeasure :=
  (transformed_int S x y).integral_prod_left

theorem body_coordinates (S : Scene) (x y : Point) :
    shiftMass S x y = ∫ θ, distance (mark (interior S.K)) (spin θ (y-x)) ∂orientMeasure := by
  let D := interior S.K
  have he : ground S plane x ∆ ground S plane y = plane ∩ (fiber D x ∆ fiber D y) := by
    ext; simp only [ground,Set.mem_symmDiff,mem_inter_iff,D]; tauto
  have hm := (fiber_meas (H := D) isOpen_interior.measurableSet x).symmDiff
    (fiber_meas (H := D) isOpen_interior.measurableSet y)
  rw [shiftMass,he,measureReal_def,restrict_plane,← (anchored_preserving x).measure_preimage
    hm.nullMeasurableSet]
  change poseMeasure.real _ = _
  rw [← integral_indicator_one (hm.preimage (anchored_preserving x).measurable)]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall (change_set D x y))) ?_
  exact integral_prod _ (transformed_int S x y)

end Variation

end RsaFormal.ForceFront.Fluctuation
