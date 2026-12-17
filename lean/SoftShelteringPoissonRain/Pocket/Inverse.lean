import SoftShelteringPoissonRain.Pocket.Recover

/-! # An inverse Lipschitz bound on all twelve coordinates -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {a b : Box}

theorem short {x y : ℝ} (hx : |x| ≤ 1/100) (hy : |y| ≤ 1/100) (c : ℝ) :
    |c + x - (c+y)| ≤ π := by
  rw [add_sub_add_left_eq_sub]
  linarith [abs_sub x y,pi_gt_three]

theorem offset_dev (ha : Valid a) (hb : Valid b) (i) :
    |offset a i - offset b i| ≤ 14*deviation a b := by
  have hh := inverse_angle ha.inner_band.1 hb.inner_band.1 (short (ha.tilt i) (hb.tilt i) (direction i))
  have he := hh.trans (mul_le_mul_of_nonneg_left (common_origin ha hb (xi a i) (xi b i))
    (by norm_num : (0:ℝ) ≤ 2))
  rw [add_sub_add_left_eq_sub] at he
  linarith

theorem guard_dev (ha : Valid a) (hb : Valid b) (i) :
    |(a (outer i)).2 - (b (outer i)).2| ≤ 14*deviation a b := by
  have hh := inverse_angle (show 1 ≤ guardRad a i by linarith [(ha.outer_band i).1])
    (show 1 ≤ guardRad b i by linarith [(hb.outer_band i).1])
    (short (ha.angle i) (hb.angle i) (middle i))
  have he := hh.trans (mul_le_mul_of_nonneg_left (common_origin ha hb (yi a i) (yi b i))
    (by norm_num : (0:ℝ) ≤ 2))
  rw [add_sub_add_left_eq_sub] at he
  linarith

theorem radius_dev (ha : Valid a) (hb : Valid b) (i) :
    |(a (outer i)).1 - (b (outer i)).1| ≤ 7*deviation a b := by
  let x := orbit 0 (guardRad a i) (guardAngle a i)
  let y := orbit 0 (guardRad b i) (guardAngle b i)
  have hh : euclid x y ≤ 7*deviation a b := common_origin ha hb (yi a i) (yi b i)
  have hx : euclid x 0 = 5/4 + (a (outer i)).1 :=
    orbit_dist _ (show 0 ≤ guardRad a i by linarith [(ha.outer_band i).1]) _
  have hy : euclid y 0 = 5/4 + (b (outer i)).1 :=
    orbit_dist _ (show 0 ≤ guardRad b i by linarith [(hb.outer_band i).1]) _
  exact abs_le.mpr ⟨by linarith [euclid_tri y x 0,euclid_sym y x],
    by linarith [euclid_tri x y 0]⟩

theorem inverse_bound (ha : Valid a) (hb : Valid b) :
    dist a b ≤ 14 * dist (layout a) (layout b) := by
  change dist a b ≤ 14 * deviation a b
  have h₀ : 0 ≤ deviation a b := dist_nonneg
  rw [dist_pi_le_iff (by positivity)]
  intro j
  rcases six j with ⟨i,rfl⟩|⟨i,rfl⟩
  · fin_cases i
    · exact (sup_le_euclid (origin a) (origin b)).trans
        ((center_dev ha hb).trans (by linarith))
    · rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
      exact max_le ((gap_dev ha hb).trans (by linarith)) (offset_dev ha hb 0)
    · rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
      exact max_le (offset_dev ha hb 1) (offset_dev ha hb 2)
  · rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact max_le ((radius_dev ha hb i).trans (by linarith)) (guard_dev ha hb i)

theorem layout_inj : Set.InjOn layout {a | Valid a} := by
  intro a ha b hb he
  have hh := inverse_bound ha hb
  rw [he,dist_self,mul_zero] at hh
  exact dist_le_zero.mp hh

theorem area_dim : Module.finrank ℝ Box = 12 := by
  simp [Box,Point,Module.finrank_pi_fintype,Module.finrank_prod]

end RsaFormal.ForceFront.Pocket
