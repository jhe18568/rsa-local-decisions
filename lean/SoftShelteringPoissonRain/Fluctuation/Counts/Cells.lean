import SoftShelteringPoissonRain.Fluctuation.Modulus.Precision

/-! # Covariance of the actual counts in translated full cells -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Grid ProbabilityTheory

variable {S : Scene} {d : ℝ}

namespace Division
variable (P : Division S (poses 0 d))

def moved (z : Point) : Division S (poses z d) where
  ι := P.ι
  fin := P.fin
  cell i := translate (0-z) ⁻¹' P.cell i
  meas i := (P.meas i).preimage (translate_preserves _).measurable
  sub i p hp := (shift_poses z 0 d p).mp (P.sub i hp)
  covers p hp := P.covers _ ((shift_poses z 0 d p).mpr hp)
  sep := fun h h' => P.sep h h'
  clique i p hp q hq := (shift_hit (S := S) rfl (0-z) p q).mp (P.clique i _ hp _ hq)

theorem moved_shift (x y : Point) (i : P.ι) (p : Pose) :
    translate (y-x) p ∈ (P.moved y).cell i ↔ p ∈ (P.moved x).cell i := by
  have he : translate (0-y) (translate (y-x) p) = translate (0-x) p := by
    ext <;> simp [translate] <;> ring
  exact iff_of_eq (congrArg (· ∈ P.cell i) he)

theorem moved_from (y : Point) (i : P.ι) (p : Pose) :
    translate y p ∈ (P.moved y).cell i ↔ p ∈ P.cell i := by
  have he : translate (0-y) (translate y p) = p := by simp [translate]
  exact iff_of_eq (congrArg (· ∈ P.cell i) he)

def pieces : ℝ := Fintype.card P.ι

theorem pieces_nn : 0 ≤ P.pieces := Nat.cast_nonneg _

end Division

namespace Counts

def N (S : Scene) (T : ℝ≥0∞) (d : ℝ) (z : Point) := number S (poses z d) T

def cellCov (S : Scene) (T : ℝ≥0∞) (d : ℝ) (i : Site) :=
  covariance (N S T d 0) (N S T d (centre 0 d i)) storm

variable (P : Division S (poses 0 d))

theorem count_cov (T) (i) : cellCov S T d i =
    ∑ a, ∑ b : P.ι, K S plane (P.cell a) ((P.moved (centre 0 d i)).cell b) T :=
  P.cov_count (P.moved _) T

include P in
theorem translate_counts (T x y) :
    covariance (N S T d x) (N S T d y) storm =
      covariance (N S T d 0) (N S T d (y-x)) storm := by
  rw [N,N,N,N,(P.moved x).cov_count (P.moved y),P.cov_count (P.moved _)]
  change (∑ a : P.ι, ∑ b : P.ι, K _ _ _ _ _) = (∑ a : P.ι, ∑ b : P.ι, K _ _ _ _ _)
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Eq.symm ?_
  apply shift_K S x (P.meas _) ((P.moved x).meas _) (P.moved_from _ _)
    ((P.moved (y-x)).meas _) ((P.moved y).meas _)
  simpa using P.moved_shift (y-x) y b

theorem stationary_counts (S : Scene) (T d z i j) :
    covariance (N S T d (centre z d i)) (N S T d (centre z d j)) storm =
      cellCov S T d (j-i) := by
  have he : centre z d j - centre z d i = centre 0 d (j-i) := by
    ext <;> simp [centre] <;> ring
  rw [translate_counts (Division.build S (poses_meas 0 d) (poses_bounded _ _)),he]
  rfl

theorem centre_distance (hd : 0 < d) (i : Site) :
    dist 0 (centre 0 d i) = (rad i:ℝ)*d := by
  simp only [centre,Prod.fst_zero,Prod.snd_zero,zero_add,Prod.dist_eq,Real.dist_eq,
    zero_sub,abs_neg,abs_mul,abs_of_pos hd,rad,Nat.cast_max,
    max_mul_of_nonneg _ _ hd.le]
  have h (a : ℤ) : |(a:ℝ)| = (a.natAbs:ℝ) := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  rw [h,h]

end Counts

end RsaFormal.ForceFront.Fluctuation
