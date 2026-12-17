import SoftShelteringPoissonRain.Rods.Compensation

/-! # A continuous hierarchy on the infinite line, obtained from the rain -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

open scoped Topology
variable {a b t : ℝ}

theorem front_int (a b t : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun x => Q (left a x) (right b x) t) μ :=
  bounded_integral (front_meas measurable_id measurable_const _ _) (fun _ => Q_bounds _ _ _)

theorem intensity_anti (a b) : Antitone (intensityAt a b) := by
  intro s t h
  exact integral_mono (front_int _ _ _ _) (front_int _ _ _ _) (fun _ => Q_anti _ _ h)

theorem intensity_nn (a b s) : 0 ≤ intensityAt a b s :=
  integral_nonneg fun _ => (Q_bounds _ _ _).1

theorem Q_all (a b t) :
    Q a b t = 1 - ∫ s in (0:ℝ)..max 0 t, intensityAt a b s := by
  have he : Q a b t = Q a b (max 0 t) := by
    rcases le_total 0 t with h|h
    · rw [max_eq_right h]
    · rw [max_eq_left h,Q_zero]
      exact le_antisymm (Q_bounds _ _ _).2 ((Q_zero a b).symm.trans_le (Q_anti a b h))
  linarith only [he,compensation a b (le_max_left 0 t)]

theorem Q_cont (a b) : Continuous (Q a b) := by
  rw [show Q a b = _ from funext (Q_all a b)]
  exact continuous_const.sub ((intervalIntegral.continuous_primitive
    (fun _ _ => (intensity_anti a b).intervalIntegrable) 0).comp
      (continuous_const.max continuous_id))

theorem intensity_cont (a b) : Continuous (intensityAt a b) := by
  exact continuous_of_dominated (F := fun t x => Q (left a x) (right b x) t)
    (fun t => (front_meas measurable_id measurable_const _ _).aestronglyMeasurable)
    (fun t => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (Q_bounds _ _ _).1]
      exact (Q_bounds _ _ _).2)
    (integrable_const (1:ℝ)) (Eventually.of_forall fun _ => Q_cont _ _)

theorem Q_deriv (a b) (ht : 0 < t) : HasDerivAt (Q a b) (-intensityAt a b t) t := by
  have hi := intensity_cont a b
  have h := intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable 0 t)
    (hi.stronglyMeasurableAtFilter _ _) hi.continuousAt
  refine (h.const_sub 1).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with s hs
  rw [Q_all,max_eq_right hs.le]

theorem intensity_interval (hab : a ≤ b) (t) :
    intensityAt a b t = ∫ x in a..b, Q (left a x) (right b x) t := by
  rw [intervalIntegral.integral_of_le hab,integral_Ioc_eq_integral_Ioo]
  rfl

theorem front_interval (a b t x y) :
    IntervalIntegrable (fun u => Q (left a u) (right b u) t) volume x y := by
  rw [intervalIntegrable_iff,uIoc]
  exact front_int _ _ _ _

theorem left_front (hab : a+2 ≤ b) (t : ℝ) :
    (∫ x in a..a+1, Q (left a x) (right b x) t) =
    ∫ u in (0:ℝ)..1, Q (a-u) b t := by
  have h := intervalIntegral.integral_comp_sub_left (fun u => Q (a-u) b t)
    (a := a) (b := a+1) (a+1)
  rw [sub_self,add_sub_cancel_left] at h
  rw [← h]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (by linarith : a ≤ a+1)] at hx
  dsimp only [left,right]
  rw [min_eq_right (by linarith [hx.2]),max_eq_left (by linarith [hx.2])]
  rw [show a-(a+1-x) = x-1 by ring]

theorem right_front (hab : a+2 ≤ b) (t : ℝ) :
    (∫ x in b-1..b, Q (left a x) (right b x) t) =
    ∫ u in (0:ℝ)..1, Q a (b+u) t := by
  have h := intervalIntegral.integral_comp_sub_right (fun u => Q a (b+u) t)
    (a := b-1) (b := b) (b-1)
  rw [sub_self,sub_sub_cancel] at h
  rw [← h]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (by linarith : b-1 ≤ b)] at hx
  dsimp only [left,right]
  rw [min_eq_left (by linarith [hx.1]),max_eq_right (by linarith [hx.1])]
  rw [show b+(x-(b-1)) = x+1 by ring]

theorem hierarchy (hab : a+2 ≤ b) (t : ℝ) :
    intensityAt a b t = (b-a-2)*Q a b t +
      ((∫ u in (0:ℝ)..1, Q (a-u) b t) + ∫ u in (0:ℝ)..1, Q a (b+u) t) := by
  have hm : (∫ x in a+1..b-1, Q (left a x) (right b x) t) = (b-a-2)*Q a b t := by
    have he : (∫ x in a+1..b-1, Q (left a x) (right b x) t) =
        ∫ _ in a+1..b-1, Q a b t := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by linarith : a+1 ≤ b-1)] at hx
      dsimp only [left,right]
      rw [min_eq_left (by linarith [hx.1]),max_eq_left (by linarith [hx.2])]
    rw [he,intervalIntegral.integral_const,smul_eq_mul]
    ring
  rw [intensity_interval (by linarith : a ≤ b),← intervalIntegral.integral_add_adjacent_intervals
    (front_interval a b t a (b-1)) (front_interval a b t (b-1) b),
    ← intervalIntegral.integral_add_adjacent_intervals (front_interval a b t a (a+1))
      (front_interval a b t (a+1) (b-1)),hm,left_front hab t,right_front hab t]
  ring

end RsaFormal.ForceFront.Rods
