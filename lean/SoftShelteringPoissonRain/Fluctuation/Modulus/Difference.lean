import SoftShelteringPoissonRain.Fluctuation.Area.Rectangle

/-! # The exact one-sided shift cost in terms of clique intensities -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open scoped symmDiff

def shiftMass (S : Scene) (x y : Point) :=
  poseMeasure.real (ground S plane x ∆ ground S plane y)

theorem cover_loss (S : Scene) (T x y) :
    storm.real (cover S T x \ cover S T y) =
      poseMeasure.real (ground S plane x \ ground S plane y) * density S T -
      storm.real (hitEvent S plane (ground S plane x \ ground S plane y) T ∩ cover S T y) := by
  let A := ground S plane x
  let B := ground S plane y
  have he : cover S T x \ cover S T y = hitEvent S plane (A \ B) T \ cover S T y := by
    ext ω
    constructor
    · rintro ⟨⟨p,hp,hx,ht⟩,h⟩
      exact ⟨⟨p,hp,⟨hx,fun hy => h ⟨p,hp,hy,ht⟩⟩,ht⟩,h⟩
    · rintro ⟨⟨p,hp,hx,ht⟩,h⟩
      exact ⟨⟨p,hp,hx.1,ht⟩,h⟩
  have ha := ((ground_clique S x).sub (show A \ B ⊆ _ from sdiff_subset)).probability
    ((ground_meas _ plane_meas _).diff (ground_meas _ plane_meas _))
    ((ground_bounded _ _).subset sdiff_subset) (sdiff_subset.trans inter_subset_left) T
  rw [he,← ha,eq_sub_iff_add_eq,add_comm]
  exact measureReal_inter_add_sdiff (cover_meas _ _ _)

theorem shift_cost (S : Scene) (T x y) :
    storm.real (cover S T x \ cover S T y) ≤ density S T / 2 * shiftMass S x y := by
  have h₁ := measureReal_inter_add_sdiff (μ := storm) (s := cover S T x) (cover_meas S T y)
  have h₂ := measureReal_inter_add_sdiff (μ := storm) (s := cover S T y) (cover_meas S T x)
  rw [inter_comm,cover_probability] at h₂
  rw [cover_probability] at h₁
  have h (a b) : storm.real (cover S T a \ cover S T b) ≤
      poseMeasure.real (ground S plane a \ ground S plane b) * density S T := by
    rw [cover_loss]
    exact sub_le_self _ measureReal_nonneg
  rw [shiftMass,measureReal_symmDiff_eq (ground_meas S plane_meas _) (ground_meas S plane_meas _)
    (ground_bounded _ _).measure_lt_top.ne (ground_bounded _ _).measure_lt_top.ne]
  linarith only [h₁,h₂,h x y,h y x]

theorem shift_bound (S : Scene) (T x y) :
    |kernel S T x - kernel S T y| ≤ density S T / 2 * shiftMass S x y := by
  change |cov (cover S T 0) (cover S T x) - cov (cover S T 0) (cover S T y)| ≤ _
  rw [cov_sym,cov_sym (cover S T 0) (cover S T y)]
  apply replace_left (cover_meas _ _ _) (shift_cost _ _ _ _)
  rw [shiftMass,symmDiff_comm]
  exact shift_cost _ _ _ _

end RsaFormal.ForceFront.Fluctuation
