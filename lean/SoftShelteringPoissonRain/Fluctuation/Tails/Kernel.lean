import SoftShelteringPoissonRain.Fluctuation.Tails.Summation

/-! # Jointly measurable coverage field and its displacement covariance -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

def cover (S : Scene) (T : ℝ≥0∞) (x : Point) := hitEvent S plane (ground S plane x) T

def theta (S : Scene) (T : ℝ≥0∞) := storm.real (cover S T 0)

def kernel (S : Scene) (T : ℝ≥0∞) (h : Point) :=
  K S plane (ground S plane 0) (ground S plane h) T

theorem cover_meas (S : Scene) (T x) : MeasurableSet (cover S T x) :=
  event_meas S plane_meas (ground_meas _ plane_meas _) _

theorem cover_joint (S : Scene) (T) :
    MeasurableSet {z : Point × Sample | z.2 ∈ cover S T z.1} := by
  let F := fun w : Point × Sample => cut (space plane) w.2
  have hf : Measurable F := (cut_meas (plane_meas.preimage measurable_fst)).comp measurable_snd
  have he (w : Point × Sample) : w.2 ∈ cover S T w.1 ↔
      ∃ p ∈ raw (F w), chosen S (raw (F w)) p ∧ p.1 ∈ ground S plane w.1 ∧ p ∈ active T := by
    rw [show raw (F w) = _ from raw_cut _ _]
    simp only [cover,hitEvent,eventAt,mem_ofPred_eq,winnersAt,and_assoc]
  simp only [he]
  exact (search hf (P := fun w p => chosen S (raw (F w)) p ∧
    p.1 ∈ ground S plane w.1 ∧ p ∈ active T)
    (((chosen_meas _).comp (hf.prodMap measurable_id)).and
      (((plane_meas.mem.comp measurable_snd.fst).and
        ((fiber_joint isOpen_interior.measurableSet).mem.comp
          (measurable_fst.fst.prodMk measurable_snd.fst))).and
        ((Positive.active_meas T).mem.comp measurable_snd)))).setOf

theorem kernel_meas (S : Scene) (T) : Measurable (kernel S T) := by
  have hm := cover_joint S T
  exact (measurable_measure_prodMk_left (ν := storm)
    (((cover_meas S T 0).preimage measurable_snd).inter hm)).ennreal_toReal.sub
      (measurable_const.mul (measurable_measure_prodMk_left (ν := storm) hm).ennreal_toReal)

theorem kernel_abs (S : Scene) (T h) : |kernel S T h| ≤ 1/4 :=
  cov_quarter _ (cover_meas S T h)

theorem theta_eq (S : Scene) (T) :
    theta S T = 1-emptyProb S plane (ground S plane 0) T := by
  change hitProb S plane (ground S plane 0) T = _
  linarith only [prob_sum S plane_meas (ground_meas S plane_meas 0) T]

theorem kernel_Q (S : Scene) (T h) : kernel S T h =
    emptyProb S plane (ground S plane 0 ∪ ground S plane h) T -
      emptyProb S plane (ground S plane 0) T * emptyProb S plane (ground S plane h) T :=
  union_formula S plane_meas (ground_meas S plane_meas _) (ground_meas S plane_meas _) T

theorem kernel_zero (S : Scene) (T) : kernel S T 0 = theta S T * (1-theta S T) := by
  rw [kernel_Q,union_self,theta_eq]
  ring

end RsaFormal.ForceFront.Fluctuation
