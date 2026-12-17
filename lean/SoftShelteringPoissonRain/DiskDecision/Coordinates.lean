import SoftShelteringPoissonRain.DiskDecision.Conflict

/-! # Euclidean coordinates for local disk configurations -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

def dot (u v : Point) := u.1*v.1 + u.2*v.2

def turn (u : Point) : Point := (-u.2,u.1)

def det (u v : Point) := u.1*v.2-u.2*v.1

def len (u : Point) := euclid u 0

def blend (x y : Point) (t : ℝ) : Point := x + t • (y-x)

variable {x y : Point}

theorem dot_sub (x y z : Point) : dot (x-y) z = dot x z - dot y z := by
  simp [dot]; ring

theorem dot_sub_right (x y z : Point) : dot x (y-z) = dot x y - dot x z := by
  simp [dot]; ring

theorem det_sub_right (x y z : Point) : det x (y-z) = det x y - det x z := by
  simp [det]; ring

theorem dot_comm (x y : Point) : dot x y = dot y x := by unfold dot; ring

theorem len_nn (x : Point) : 0 ≤ len x := euclid_nn _ _

@[simp] theorem len_sub (x y : Point) : len (x-y) = euclid x y := by
  rw [len,← sq_eq_sq₀ (euclid_nn _ _) (euclid_nn _ _),euclid_sq,euclid_sq]
  simp

theorem len_sq (x : Point) : len x ^ 2 = dot x x := by
  rw [len,euclid_sq]
  simp [dot,pow_two]

@[simp] theorem zero_dist (x : Point) : euclid x x = 0 := by simp [euclid]

@[simp] theorem len_zero : len 0 = 0 := zero_dist _

@[simp] theorem zero_iff : euclid x y = 0 ↔ x = y := by
  rw [euclid,dist_eq_zero,Complex.ext_iff,Prod.ext_iff]

theorem len_pos (h : x ≠ 0) : 0 < len x :=
  (len_nn x).lt_of_ne (Ne.symm (mt zero_iff.mp h))

theorem len_smul (t : ℝ) (x : Point) : len (t • x) = |t| * len x := by
  rw [← sq_eq_sq₀ (len_nn _) (mul_nonneg (abs_nonneg _) (len_nn _)),
    mul_pow,sq_abs,len_sq,len_sq]
  simp [dot]; ring

theorem move_dist (p v : Point) {t : ℝ} (ht : 0 ≤ t) : euclid (p+t • v) p = t*len v := by
  rw [← len_sub,add_sub_cancel_left,len_smul,abs_of_nonneg ht]

theorem move_sq (p v a : Point) (t : ℝ) :
    euclid (p+t • v) a ^ 2 =
      euclid p a ^ 2 + 2*t*dot (p-a) v + t^2*len v^2 := by
  simp [euclid_sq,len_sq,dot]; ring

@[simp] theorem blend_zero (x y : Point) : blend x y 0 = x := by simp [blend]
@[simp] theorem blend_one (x y : Point) : blend x y 1 = y := by simp [blend]

theorem blend_length (x y : Point) {t : ℝ} (ht : 0 ≤ t) :
    euclid (blend x y t) x = t*euclid y x := by
  rw [blend,move_dist _ _ ht,len_sub]

theorem blend_span (x y : Point) {s t : ℝ} (hst : s ≤ t) :
    euclid (blend x y t) (blend x y s) = (t-s)*euclid y x := by
  rw [← len_sub,blend,blend,add_sub_add_left_eq_sub,← sub_smul,len_smul,
    abs_of_nonneg (sub_nonneg.mpr hst),len_sub]

theorem blend_sq (x y a : Point) (t : ℝ) :
    euclid (blend x y t) a ^ 2 =
      (1-t)*euclid x a ^ 2 + t*euclid y a ^ 2 - t*(1-t)*euclid x y ^ 2 := by
  simp [blend,euclid_sq]; ring

theorem dot_sq (x y : Point) :
    dot x y ^ 2 + det x y ^ 2 = len x ^ 2 * len y ^ 2 := by
  simp only [len_sq,dot,det]; ring

theorem dot_bound (x y : Point) : |dot x y| ≤ len x * len y := by
  rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg (len_nn _) (len_nn _)),sq_abs,mul_pow,
    ← dot_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem chord (a b x : Point) :
    2*dot (b-a) (x-a) = euclid b a^2 + euclid x a^2 - euclid x b^2 := by
  simp [dot,euclid_sq]; ring

theorem projected_span (v a x y : Point) :
    (dot v (x-a) - dot v (y-a))^2 + (det v (x-a) - det v (y-a))^2 =
      len v ^ 2 * euclid x y^2 := by
  rw [← dot_sub_right,← det_sub_right,sub_sub_sub_cancel_right,dot_sq,len_sub]

theorem normal_span {v u : Point} (h : dot v u = 0) (w : Point) :
    (len v*len u)^2*len w^2 =
      (len v*dot u w)^2 + (len u*dot v w)^2 := by
  have he : (len v*len u)^2*len w^2 -
      ((len v*dot u w)^2 + (len u*dot v w)^2) =
      dot v u * (dot v u * len w^2 - 2*dot v w*dot u w) := by
    simp only [mul_pow,len_sq,dot]; ring
  rw [h,zero_mul] at he
  exact sub_eq_zero.mp he

end RsaFormal.ForceFront.DiskDecision
