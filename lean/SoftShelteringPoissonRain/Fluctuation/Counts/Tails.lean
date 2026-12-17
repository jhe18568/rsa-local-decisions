import SoftShelteringPoissonRain.Fluctuation.Counts.Shells

/-! # Both count-covariance tail sums and truncated weighted reads -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Grid

namespace Counts

def tail (S : Scene) (T : ℝ≥0∞) (d : ℝ) (m : ℕ) :=
  ∑' i, outer m (fun i => |cellCov S T d i|) i

def weighted (S : Scene) (T : ℝ≥0∞) (d : ℝ) (w : Site → ℝ) :=
  (∑' i, w i * cellCov S T d i) / d^2

def unit (S : Scene) (T : ℝ≥0∞) (d : ℝ) :=
  (∑' i, cellCov S T d i) / d^2

theorem weighted_one (S : Scene) (T d) : weighted S T d (fun _ => 1) = unit S T d := by
  simp [weighted,unit]

variable {S : Scene} {d t : ℝ} {m : ℕ} (P : Division S (poses 0 d))

theorem finite_tail (hd : 0 < d) (hr : enclosing S (d/2)) (ht : 0 ≤ t) (m) :
    tail S (ENNReal.ofReal t) d m ≤ P.pieces^2 * tail76 (d^2*t) m :=
  (count_tail (f := cellCov S (ENNReal.ofReal t) d) (sq_nonneg _) (finite_nonneg (by positivity))
    (finite_series (by positivity) m) (fun _ _ _ h => finite_counts P hd hr ht h)).2

theorem all_tail (hd : 0 < d) (hr : enclosing S (d/2)) (hm : start S d t m) (T) :
    tail S T d m ≤ P.pieces^2 * R m :=
  (count_tail (f := cellCov S T d) (sq_nonneg _) rate_nonneg (R_series m)
    (fun _ hj _ h => all_counts P hd hr hm hj h T)).2

theorem absolute (hd : 0 < d) (hr : enclosing S (d/2)) (T) :
    Summable (fun i => |cellCov S T d i|) := by
  let A := Division.build S (poses_meas 0 d) (poses_bounded _ _)
  obtain ⟨t,m,hm⟩ := start_exists hd hr
  exact (count_tail (sq_nonneg (A.pieces)) rate_nonneg (R_series m)
    (fun _ hj _ h => all_counts A hd hr hm hj h T)).1

theorem weighted_sum (hd : 0 < d) (hr : enclosing S (d/2)) (T)
    {w : Site → ℝ} (hw : ∀ i, w i ∈ Icc (0:ℝ) 1) :
    Summable (fun i => w i * cellCov S T d i) := by
  refine (absolute hd hr T).of_norm_bounded ?_
  intro i
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw i).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (hw i).2

theorem outer_sum {f : Site → ℝ} (hf : Summable f) (m) :
    Summable (outer m f) ∧ ∑' i, outer m f i = (∑' i, f i) - ∑ i ∈ block m, f i := by
  have he : outer m f = (block m : Set Site)ᶜ.indicator f := by
    ext; simp [outer,indicator]
  rw [he]
  have ha := hf.indicator (block m : Set Site)
  have hb := hf.indicator (block m : Set Site)ᶜ
  refine ⟨hb,eq_sub_iff_add_eq.mpr ?_⟩
  have ht : (∑' i, (block m : Set Site).indicator f i) = ∑ i ∈ block m, f i := by
    rw [tsum_eq_sum (s := block m) (fun i hi => indicator_of_notMem hi _)]
    exact Finset.sum_congr rfl fun i hi => indicator_of_mem hi _
  rw [← ht,← hb.tsum_add ha]
  exact tsum_congr fun i => congrFun (indicator_compl_add_self (block m : Set Site) f) i

theorem truncate (hd : 0 < d) (hr : enclosing S (d/2)) (T m)
    {w : Site → ℝ} (hw : ∀ i, w i ∈ Icc (0:ℝ) 1) :
    |weighted S T d w - (∑ i ∈ block m, w i * cellCov S T d i) / d^2| ≤ tail S T d m / d^2 := by
  obtain ⟨hs,he⟩ := outer_sum (weighted_sum hd hr T hw) m
  have h := (outer_sum (absolute hd hr T) m).1
  rw [weighted,← sub_div,abs_div,abs_of_nonneg (sq_nonneg d),← he,← Real.norm_eq_abs]
  refine div_le_div_of_nonneg_right ((norm_tsum_le_tsum_norm hs.norm).trans
    (hs.norm.tsum_le_tsum ?_ h)) (sq_nonneg _)
  intro i
  simp only [outer,Real.norm_eq_abs]
  split
  · rw [abs_mul,abs_of_nonneg (hw i).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hw i).2
  · simp

end Counts

end RsaFormal.ForceFront.Fluctuation
