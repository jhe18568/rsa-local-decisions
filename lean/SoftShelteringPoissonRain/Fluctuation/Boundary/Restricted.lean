import SoftShelteringPoissonRain.Fluctuation.Counts.Precision

/-! # The field of material carried by winners whose reference pose is in C -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open ProbabilityTheory

namespace Edge

def event (S : Scene) (T : ℝ≥0∞) (C : Set Pose) (x : Point) :=
  hitEvent S plane (ground S C x) T

def field (S : Scene) (T : ℝ≥0∞) (C : Set Pose) (ω : Sample) (x : Point) :=
  flag (event S T C x) ω

def readout (S : Scene) (T : ℝ≥0∞) (C : Set Pose) (W : Set Point) (ω : Sample) :=
  ∫ x in W, field S T C ω x

def pair (S : Scene) (T : ℝ≥0∞) (C : Set Pose) (x y : Point) :=
  cov (event S T C x) (event S T C y)

variable {C : Set Pose} {S : Scene} {T : ℝ≥0∞} {W : Set Point}

theorem event_measurable (S : Scene) (T) (hc : MeasurableSet C) (x) :
    MeasurableSet (event S T C x) := event_meas _ plane_meas (ground_meas _ hc _) _

theorem field_joint (S : Scene) (T) (hc : MeasurableSet C) :
    MeasurableSet {z : Point × Sample | z.2 ∈ event S T C z.1} := by
  let F := fun w : Point × Sample => cut (space plane) w.2
  have hf : Measurable F := (cut_meas (plane_meas.preimage measurable_fst)).comp measurable_snd
  have he (w : Point × Sample) : w.2 ∈ event S T C w.1 ↔
      ∃ p ∈ raw (F w), chosen S (raw (F w)) p ∧ p.1 ∈ ground S C w.1 ∧ p ∈ active T := by
    rw [show raw (F w) = _ from raw_cut _ _]
    simp only [event,hitEvent,eventAt,mem_ofPred_eq,winnersAt,and_assoc]
  simp only [he]
  exact (search hf (P := fun w p => chosen S (raw (F w)) p ∧
    p.1 ∈ ground S C w.1 ∧ p ∈ active T)
    (((chosen_meas _).comp (hf.prodMap measurable_id)).and
      (((hc.mem.comp measurable_snd.fst).and
        ((fiber_joint isOpen_interior.measurableSet).mem.comp
          (measurable_fst.fst.prodMk measurable_snd.fst))).and
        ((Positive.active_meas T).mem.comp measurable_snd)))).setOf

theorem field_meas (S : Scene) (T) (hc : MeasurableSet C) :
    Measurable (Function.uncurry (field S T C)) := by
  have hm := (field_joint S T hc).preimage measurable_swap
  exact measurable_one.indicator hm

theorem field_norm (S : Scene) (T C ω x) : ‖field S T C ω x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,field,abs_of_nonneg (flag_mem _ _).1]; exact (flag_mem _ _).2

theorem pair_meas (S : Scene) (T) (hc : MeasurableSet C) :
    Measurable (Function.uncurry (pair S T C)) := by
  have he := field_joint S T hc
  have h : MeasurableSet {z : (Point × Point) × Sample |
      z.2 ∈ event S T C z.1.1 ∩ event S T C z.1.2} :=
    (he.preimage (measurable_fst.fst.prodMk measurable_snd)).inter
      (he.preimage (measurable_fst.snd.prodMk measurable_snd))
  have hm := (measurable_measure_prodMk_left (ν := storm) he).ennreal_toReal
  exact (measurable_measure_prodMk_left (ν := storm) h).ennreal_toReal.sub
    ((hm.comp measurable_fst).mul (hm.comp measurable_snd))

theorem pair_int (S : Scene) (T) (hc : MeasurableSet C)
    (μ ν : Measure Point) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (Function.uncurry (pair S T C)) (μ.prod ν) :=
  (integrable_const (1/4:ℝ)).mono' (pair_meas _ _ hc).aestronglyMeasurable
    (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact cov_quarter _ (event_measurable S T hc _))

theorem readout_L2 (S : Scene) (T) (hc : MeasurableSet C) (hf : volume W ≠ ∞) :
    MemLp (readout S T C W) 2 storm := by
  apply MemLp.of_bound (field_meas S T hc).stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    (volume.real W)
  refine Eventually.of_forall fun ω => ?_
  exact norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.mpr hf) (fun x _ => field_norm S T C ω x) |>.trans_eq
    (by simp)

theorem read_full (S : Scene) (T W) : readout S T plane W = mass S T W :=
  funext fun _ => (mass_integral _ _ _ _).symm

end Edge

end RsaFormal.ForceFront.Fluctuation
