import SoftShelteringPoissonRain.Pocket.Inverse
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! # Two-sided volume control with the twelve-dimensional Haar measure -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

open scoped NNReal

variable {a b : Box}

theorem lip_volume {f : Box → Box} {s : Set Box} {L : ℝ≥0} (h : LipschitzOnWith L f s) :
    volume (f '' s) ≤ (L:ℝ≥0∞)^12 * volume s := by
  let μ : Measure Box := Measure.hausdorffMeasure (Module.finrank ℝ Box : ℝ)
  let c := μ.addHaarScalarFactor volume
  have hc : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have he : μ = c • volume := Measure.isAddLeftInvariant_eq_smul _ _
  have hm : μ (f '' s) ≤ (L:ℝ≥0∞)^(Module.finrank ℝ Box : ℝ) * μ s :=
    h.hausdorffMeasure_image_le (by positivity)
  rw [he,Measure.smul_apply,Measure.smul_apply,ENNReal.rpow_natCast,area_dim] at hm
  change (c:ℝ≥0∞) * volume (f '' s) ≤ _ * ((c:ℝ≥0∞) * volume s) at hm
  rw [mul_left_comm] at hm
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.coe_ne_zero.mpr hc.ne') ENNReal.coe_ne_top).mp hm

theorem layout_lower {A : Set Box} (h : A ⊆ {a | Valid a}) :
    volume A ≤ (14:ℝ≥0∞)^12 * volume (layout '' A) := by
  let g := Function.invFunOn layout A
  have hi := (layout_inj.mono h).leftInvOn_invFunOn
  have hl : LipschitzOnWith 14 g (layout '' A) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    unfold g
    rw [hi hx,hi hy]
    simpa using inverse_bound (h hx) (h hy)
  have hv := lip_volume hl
  have he : g '' (layout '' A) = A := by
    rw [Set.image_image]
    exact Set.image_congr (show Set.EqOn (fun x => g (layout x)) id A from hi) |>.trans (image_id _)
  simpa only [he,ENNReal.coe_ofNat] using hv

theorem coordinate_bound (a b : Box) (i : Fin 6) :
    |(a i).1-(b i).1| ≤ dist a b ∧ |(a i).2-(b i).2| ≤ dist a b := by
  have h := dist_le_pi_dist a b i
  rwa [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff] at h

private theorem lip_trig {f : ℝ → ℝ} (hb : ∀ t, |f t| ≤ 1)
    (hl : ∀ s t, |f s-f t| ≤ |s-t|) {x y r s u v e : ℝ}
    (hx : |x-y| ≤ e) (hr : |r-s| ≤ e) (hs : |s| ≤ 4/3) (hu : |u-v| ≤ e) :
    |x + r*f u - (y + s*f v)| ≤ 4*e := by
  rw [show x+r*f u-(y+s*f v) = x-y+(r-s)*f u+s*(f u-f v) by ring]
  have hn := (abs_nonneg _).trans hx
  have h₁ : |(r-s)*f u| ≤ e := by
    rw [abs_mul]
    exact (mul_le_mul hr (hb _) (abs_nonneg _) hn).trans_eq (mul_one _)
  have h₂ : |s*(f u-f v)| ≤ 4/3*e := by
    rw [abs_mul]
    exact mul_le_mul hs ((hl _ _).trans hu) (abs_nonneg _) (by norm_num)
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hx h₁)) h₂).trans
    (by linarith))

theorem layout_lip : LipschitzOnWith 4 layout {a | Valid a} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro a ha b hb
  rw [dist_pi_le_iff (by positivity)]
  have h (r s u v : ℝ) (hr : |r-s| ≤ dist a b) (hs : |s| ≤ 4/3) (hu : |u-v| ≤ dist a b) :
      dist (orbit (origin a) r u) (orbit (origin b) s v) ≤ (4:ℝ≥0) * dist a b := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff]
    norm_num
    exact ⟨lip_trig abs_cos_le_one abs_cos_sub_cos_le (coordinate_bound a b 0).1 hr hs hu,
      lip_trig abs_sin_le_one abs_sin_sub_sin_le (coordinate_bound a b 0).2 hr hs hu⟩
  intro j
  change Valid b at hb
  rcases six j with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [xi,xi]
    apply h
    · rw [add_sub_add_left_eq_sub]; exact (coordinate_bound a b 1).1
    · rw [abs_of_nonneg (by linarith [hb.inner_band.1] : 0 ≤ 1+gap b)]
      linarith [hb.inner_band.2]
    · rw [alpha,alpha,add_sub_add_left_eq_sub]
      fin_cases i
      · exact (coordinate_bound a b 1).2
      · exact (coordinate_bound a b 2).1
      · exact (coordinate_bound a b 2).2
  · rw [yi,yi]
    apply h
    · rw [guardRad,guardRad,add_sub_add_left_eq_sub]; exact (coordinate_bound _ _ _).1
    · obtain ⟨h₁,h₂⟩ := hb.outer_band i
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · rw [guardAngle,guardAngle,add_sub_add_left_eq_sub]; exact (coordinate_bound _ _ _).2

theorem layout_upper {A : Set Box} (h : A ⊆ {a | Valid a}) :
    volume (layout '' A) ≤ (4:ℝ≥0∞)^12 * volume A := by
  simpa only [ENNReal.coe_ofNat] using lip_volume (layout_lip.mono h)

theorem layout_meas {A : Set Box} (hm : MeasurableSet A) (h : A ⊆ {a | Valid a}) :
    MeasurableSet (layout '' A) :=
  hm.image_of_continuousOn_injOn layout_cont.continuousOn (layout_inj.mono h)

end RsaFormal.ForceFront.Pocket
