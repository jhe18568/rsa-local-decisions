import SoftShelteringPoissonRain.Fluctuation.LocalTest.TreePrice

/-! # An unconditional bound even for adversarial selections -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Test

variable {S : Scene} {B D : Set Pose} {s u : ℝ}

theorem gap_bound (S : Scene) (hb : MeasurableSet B) (hb' : Bornology.IsBounded B)
    (hs : 0 ≤ s) (k : ℕ) (hd : MeasurableSet D) (hf : Bornology.IsBounded D) (hu : 0 ≤ u) :
    storm {ω | longGap S B s k D u (raw ω)} ≤ cost S B s k D := by
  induction k generalizing D u with
  | zero =>
    by_cases he : 0 < poseMeasure.real D
    · simp only [longGap,he,true_and,cost,ite_true]
      rw [vacant_prob hd hf hu (le_add_of_nonneg_right hs),add_sub_cancel_left]
      exact le_rfl
    · simp [longGap,cost,he]
  | succ k ih =>
    by_cases he : 0 < poseMeasure.real D
    · simp only [longGap,he,true_and,cost,ite_true]
      refine le_min prob_le_one ?_
      refine (candidates (P := advance S B s k D u) hb' (fun _ _ h => h.1)
        (advance_meas S hb s k hd u)).trans ?_
      let f := fun p => cost S B s k (D \ ban S p)
      have hm : Measurable f := cost_meas S B s k ((fixed hd).shrink S measurable_id)
      rw [← price hu he f hm,← lintegral_indicator (hb.prod measurableSet_Ioi)]
      refine lintegral_mono fun p => ?_
      by_cases hp : p ∈ B ×ˢ Ioi u
      · rw [indicator_of_mem hp,separate_time S hb s k hd hf hu hp]
        exact mul_le_mul_right (ih (hd.diff (ban_meas S _)) (hf.subset sdiff_subset)
          (hu.trans (le_of_lt hp.2))) _
      · simp [hp,advance]
    · simp [longGap,cost,he]

def sumBound (S : Scene) (B D : Set Pose) (M : ℕ) (t : ℝ) :=
  ∑ k ∈ Finset.range (M+1), cost S B (t/((M:ℝ)+1)) k D

theorem decay_cost (S : Scene) (hb' : Bornology.IsBounded B) (k : ℕ)
    (hd : MeasurableSet D) :
    Tendsto (fun s => cost S B s k D) atTop (nhds 0) := by
  induction k generalizing D with
  | zero =>
    by_cases he : 0 < poseMeasure.real D
    · simp only [cost,he,ite_true,noArrival]
      have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const he)
      simpa [Function.comp_def,mul_comm] using (ENNReal.continuous_ofReal.tendsto _).comp h
    · simp [cost,he]
  | succ k ih =>
    by_cases he : 0 < poseMeasure.real D
    · simp only [cost,he,ite_true]
      have hp := tendsto_lintegral_filter_of_dominated_convergence (μ := poseMeasure.restrict B)
        (F := fun s x => cost S B s k (D \ ban S x)) (f := fun _ => 0) (fun _ => 1)
        (Eventually.of_forall fun s => cost_meas S B s k ((fixed hd).shrink S measurable_id))
        ((eventually_ge_atTop 0).mono fun _ hs =>
          Eventually.of_forall fun _ => cost_le_one S B hs k _)
        (by simpa using hb'.measure_lt_top (μ := poseMeasure) |>.ne)
        (Eventually.of_forall fun _ => ih (hd.diff (ban_meas S _)))
      rw [lintegral_zero] at hp
      have hh := ENNReal.Tendsto.mul hp (Or.inr ENNReal.ofReal_ne_top)
        (tendsto_const_nhds (x := ENNReal.ofReal (1/poseMeasure.real D))) (Or.inr ENNReal.zero_ne_top)
      simpa using (tendsto_const_nhds (x := (1:ℝ≥0∞))).min hh
    · simp [cost,he]

theorem decay_sum (S : Scene) (hb' : Bornology.IsBounded B) (hd : MeasurableSet D) (M : ℕ) :
    Tendsto (sumBound S B D M) atTop (nhds 0) := by
  have h (k : ℕ) (_ : k ∈ Finset.range (M+1)) :
      Tendsto (fun t => cost S B (t/((M:ℝ)+1)) k D) atTop (nhds 0) :=
    (decay_cost S hb' k hd).comp (tendsto_id.atTop_div_const (by positivity))
  unfold sumBound
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum _ h

end Test

end RsaFormal.ForceFront.Fluctuation
