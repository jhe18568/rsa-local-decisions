import SoftShelteringPoissonRain.Fluctuation.Counts.Cells

/-! # From one pair of subcells to a whole centre-count covariance -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Grid ProbabilityTheory

theorem sum_abs_bound {ι : Type} [Fintype ι] (f : ι → ℝ) {c}
    (hf : ∀ i, |f i| ≤ c) : |∑ i, f i| ≤ (Fintype.card ι:ℝ)*c := by
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun i _ => hf i)).trans_eq (by simp))

theorem matrix_abs_bound {ι : Type} [Fintype ι] (f : ι → ι → ℝ) {c}
    (hf : ∀ i j, |f i j| ≤ c) : |∑ i, ∑ j, f i j| ≤ (Fintype.card ι:ℝ)^2*c := by
  rw [sq,mul_assoc]
  exact sum_abs_bound _ fun i => sum_abs_bound _ (hf i)

namespace Counts

variable {S : Scene} {d t : ℝ} {m j : ℕ} {i : Site}
  (P : Division S (poses 0 d))

theorem far_site (hd : 0 < d) (h : 4*j < rad i) :
    radius d j ≤ dist (0:Point) (centre 0 d i) := by
  rw [centre_distance hd,radius]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 4*j+1 ≤ rad i from h)) hd.le

theorem finite_counts (hd : 0 < d) (hr : enclosing S (d/2)) (ht : 0 ≤ t)
    (h : 4*j < rad i) :
    |cellCov S (ENNReal.ofReal t) d i| ≤ P.pieces^2 * finiteRate (d^2*t) j := by
  rw [count_cov P]
  let Q := P.moved (centre 0 d i)
  exact matrix_abs_bound (ι := P.ι) _ fun a b =>
    finite_far hd hr (P.meas a) (Q.meas b) (P.sub a) (Q.sub b) (far_site hd h) ht

theorem all_counts (hd : 0 < d) (hr : enclosing S (d/2)) (hm : start S d t m)
    (hj : m ≤ j) (h : 4*j < rad i) (T) :
    |cellCov S T d i| ≤ P.pieces^2 * decayRate j := by
  rw [count_cov P]
  let Q := P.moved (centre 0 d i)
  exact matrix_abs_bound (ι := P.ι) _ fun a b =>
    (all_far hd hr (P.meas a) (Q.meas b) (P.sub a) (Q.sub b)
      (far_site hd h) hm.1 (hm.more hj).2.2.1 T).trans (combined_le (hm.more hj))

theorem all_bound (S : Scene) (d : ℝ) (T) (P : Division S (poses 0 d)) (i) :
    |cellCov S T d i| ≤ P.pieces^2 * (1/4) := by
  rw [count_cov P]
  exact matrix_abs_bound (ι := P.ι) _ fun _ j =>
    cov_quarter _ (event_meas S plane_meas ((P.moved (centre 0 d i)).meas j) T)

theorem cell_limit (S : Scene) (d i) :
    Tendsto (fun t => cellCov S (ENNReal.ofReal t) d i) atTop (nhds (cellCov S ⊤ d i)) :=
  (Division.build S (poses_meas _ _) (poses_bounded _ _)).limit_cov_count
    (Division.build S (poses_meas _ _) (poses_bounded _ _))

end Counts

end RsaFormal.ForceFront.Fluctuation
