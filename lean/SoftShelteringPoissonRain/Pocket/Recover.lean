import SoftShelteringPoissonRain.Pocket.Annulus
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Quantitative recovery of the moving circumcenter and the angles -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {a b : Box} {r s t u : ℝ}

theorem euclid_le (x y : Point) : euclid x y ≤ 2 * dist x y := by
  rw [← sq_le_sq₀ (euclid_nn _ _) (by positivity),euclid_sq]
  have he₁ : |x.1-y.1| ≤ dist x y := by rw [Prod.dist_eq,Real.dist_eq]; exact le_max_left _ _
  have he₂ : |x.2-y.2| ≤ dist x y := by rw [Prod.dist_eq,Real.dist_eq]; exact le_max_right _ _
  nlinarith [sq_le_sq' (abs_le.mp he₁).1 (abs_le.mp he₁).2,
    sq_le_sq' (abs_le.mp he₂).1 (abs_le.mp he₂).2,sq_nonneg (dist x y)]

def deviation (a b : Box) := dist (layout a) (layout b)

theorem point_dev (a b : Box) (i) : euclid (layout a i) (layout b i) ≤ 2 * deviation a b :=
  (euclid_le _ _).trans (mul_le_mul_of_nonneg_left (dist_le_pi_dist _ _ i) (by norm_num))

theorem recovery (ha : Valid a) (hb : Valid b) :
    gap a - gap b + 9/20*euclid (origin a) (origin b) ≤ 2 * deviation a b := by
  obtain ⟨i,hi⟩ := farthest ha (origin b)
  have he : euclid (origin b) (layout b (inner i)) = 1+gap b := by
    rw [euclid_sym,xi,orbit_dist _ (by linarith [hb.inner_band.1] : 0 ≤ 1+gap b)]
  have hh := euclid_tri (origin b) (layout b (inner i)) (layout a (inner i))
  rw [he,euclid_sym (layout b _)] at hh
  rw [euclid_sym (origin a)]
  linarith [point_dev a b (inner i)]

theorem center_dev (ha : Valid a) (hb : Valid b) :
    euclid (origin a) (origin b) ≤ 5 * deviation a b := by
  have hh := recovery hb ha
  rw [euclid_sym,show deviation b a = deviation a b from dist_comm _ _] at hh
  linarith [recovery ha hb,show 0 ≤ deviation a b from dist_nonneg]

theorem gap_dev (ha : Valid a) (hb : Valid b) : |gap a-gap b| ≤ 2 * deviation a b := by
  have he := recovery hb ha
  rw [show deviation b a = deviation a b from dist_comm _ _] at he
  exact abs_le.mpr ⟨by linarith [euclid_nn (origin b) (origin a)],
    by linarith [recovery ha hb,euclid_nn (origin a) (origin b)]⟩

theorem axis_diff (z w : Point) (r t : ℝ) :
    euclid (orbit z r t) (orbit w r t) = euclid z w := by
  rw [← sq_eq_sq₀ (euclid_nn _ _) (euclid_nn _ _),euclid_sq,euclid_sq]
  simp [orbit]

theorem common_origin (ha : Valid a) (hb : Valid b) {i} (hx : layout a i = orbit (origin a) r t)
    (hy : layout b i = orbit (origin b) s u) :
    euclid (orbit 0 r t) (orbit 0 s u) ≤ 7 * deviation a b := by
  have he : euclid (orbit 0 r t) (orbit 0 s u) =
      euclid (orbit (origin a) r t) (orbit (origin a) s u) := by
    rw [← sq_eq_sq₀ (euclid_nn _ _) (euclid_nn _ _),law_cos,law_cos]
  rw [he,← hx]
  refine (euclid_tri _ (layout b i) _).trans ?_
  have hh : euclid (layout b i) (orbit (origin a) s u) ≤ 5*deviation a b := by
    rw [hy,axis_diff,euclid_sym]
    exact center_dev ha hb
  linarith [point_dev a b i]

theorem inverse_angle (hr : 1 ≤ r) (hs : 1 ≤ s) (hu : |t-u| ≤ π) :
    |t-u| ≤ 2 * euclid (orbit 0 r t) (orbit 0 s u) := by
  let x := |t-u|/2
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ π/2 := by unfold x; linarith
  have hl : x ≤ 2 * sin x := by
    have he : 1/2 ≤ 2/π := by rw [le_div_iff₀ pi_pos]; linarith [pi_lt_four]
    linarith [mul_le_sin hx hx',mul_le_mul_of_nonneg_right he hx]
  have hh : cos (t-u) = 1 - 2*sin x ^ 2 := by
    rw [← cos_abs,show |t-u| = 2*x by unfold x;ring,cos_two_mul]
    linarith [sin_sq_add_cos_sq x]
  have h₁ : 2*sin x ≤ euclid (orbit 0 r t) (orbit 0 s u) := by
    rw [← sq_le_sq₀ (by linarith) (euclid_nn _ _),law_cos,hh]
    nlinarith [sq_nonneg (r-s),mul_le_mul_of_nonneg_right
      (show 1 ≤ r*s from one_le_mul_of_one_le_of_one_le hr hs) (sq_nonneg (sin x))]
  change |t-u| ≤ _
  unfold x at hl h₁
  linarith

end RsaFormal.ForceFront.Pocket
