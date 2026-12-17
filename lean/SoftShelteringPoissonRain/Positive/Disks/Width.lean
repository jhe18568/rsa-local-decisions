import SoftShelteringPoissonRain.Positive.Disks.Angles

/-! # Justification of the clipped compatibility angle and the absolute angular width -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Round
open Real

private def aux (u : ℝ) := (u-3/4)^2/u

private theorem aux_anti {v w : ℝ} (hv : 0 < v) (hle : v ≤ w) (hw : w ≤ 3/4) :
    aux w ≤ aux v := by
  have h₁ : w*v ≤ (3/4)^2 :=
    (mul_le_mul hw (hle.trans hw) hv.le (by norm_num)).trans_eq (sq _).symm
  unfold aux
  rw [div_le_div_iff₀ (hv.trans_le hle) hv]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr h₁)]

private theorem aux_bound {u v : ℝ} (hu : 1/4 ≤ u) (hu' : u ≤ 3/4)
    (hv : v ≤ 3/4) (hs : 1 ≤ u+v) : aux u + aux v ≤ 1 := by
  have hp : 0 < u := by linarith
  have hq : 0 < 1-u := by linarith
  refine (add_le_add le_rfl (aux_anti hq (by linarith : 1-u ≤ v) hv)).trans ?_
  have h := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hu')
  unfold aux
  field_simp
  nlinarith only [h]

private theorem beta_aux {r} (hr : r ∈ window) :
    cos (beta r)^2 = aux (r^2) := by
  rw [beta_cos hr,aux]
  have hr' : 0 < r := by linarith [hr.1]
  field_simp

private theorem beta_large {r} (hr : r ∈ window) (h : π/2 < beta r) :
    r^2 ≤ 3/4 := by
  have h' := cos_nonpos_of_pi_div_two_le_of_le h.le
    ((beta_range hr).2.le.trans (le_add_of_nonneg_right (by positivity)))
  have hr' : 0 < r := by linarith [hr.1]
  rw [beta_cos hr,sub_nonpos,le_div_iff₀ (by positivity)] at h'
  nlinarith

theorem beta_bound {r s} (hr : r ∈ window) (hs : s ∈ window) (ha : 1 ≤ r^2+s^2) :
    beta r + beta s ≤ π + π/2 := by
  obtain ⟨hr₁,hr₂⟩ := beta_range hr
  obtain ⟨hs₁,hs₂⟩ := beta_range hs
  rcases le_or_gt (beta r) (π/2) with h|h
  · linarith
  rcases le_or_gt (beta s) (π/2) with h'|h'
  · linarith
  have hb : cos (beta r)^2 + cos (beta s)^2 ≤ 1 := by
    rw [beta_aux hr,beta_aux hs]
    exact aux_bound (by nlinarith [hr.1]) (beta_large hr h) (beta_large hs h') ha
  have he : -sin (beta r) ≤ cos (beta s) := by
    nlinarith [sin_sq_add_cos_sq (beta r),sin_nonneg_of_nonneg_of_le_pi hr₁ hr₂.le]
  have hc : cos (π+π/2-beta r) = -sin (beta r) := by
    rw [show π+π/2-beta r = (π/2-beta r)+π by ring,cos_add_pi,cos_pi_div_two_sub]
  rw [← hc] at he
  have h₁ := (strictAntiOn_cos.le_iff_ge
    (show π+π/2-beta r ∈ Icc 0 π from ⟨by linarith,by linarith⟩)
    (show beta s ∈ Icc 0 π from ⟨hs₁,hs₂.le⟩)).mp he
  linarith

def width (r s : ℝ) :=
  max 0 (min (arccos (max (1-r^2-s^2) 0 / (2*r*s))) (beta r + beta s - π))

theorem clip {r s} (hr : r ∈ window) (hs : s ∈ window) :
    width r s = max 0 (min (compatibleWidth r s) (beta r + beta s - π)) := by
  unfold width compatibleWidth
  rcases le_total 0 (1-r^2-s^2) with h|h
  · rw [max_eq_left h]
  · have he : beta r+beta s - π ≤ π/2 := by linarith [beta_bound hr hs (by linarith)]
    have hr' : 0 < r := by linarith [hr.1]
    have hs' : 0 < s := by linarith [hs.1]
    have hi := arccos_le_arccos (div_nonpos_of_nonpos_of_nonneg h
      (show 0 ≤ 2*r*s by positivity))
    rw [arccos_zero] at hi
    rw [max_eq_right h,zero_div,arccos_zero,min_eq_right he,min_eq_right (he.trans hi)]

theorem width_mem (r s : ℝ) : width r s ∈ Icc 0 π :=
  ⟨le_max_left _ _,max_le pi_pos.le ((min_le_left _ _).trans (arccos_le_pi _))⟩

theorem angle_valid {S : Scene} (h : S.K = Disk.K) {z : Point} {x : vector 2}
    {r s t a : ℝ} (hr : r ∈ window) (hs : s ∈ window) (ha : |a| < π)
    (hx : (x 0).2 = orbit z r t) (hy : (x 1).2 = orbit z s (t+a)) :
    (Zone.compatiblePoses S x ∧ poseMeasure (residue S (ball z (1/2)) x) = 0) ↔
      π - |a| ≤ width r s := by
  rw [clip hr hs,le_max_iff,or_iff_right (not_le.mpr (sub_pos.mpr ha)),le_min_iff,
    ← compatible_iff h hr hs ha.le hx hy]
  refine and_congr_right fun hc => ?_
  rw [double_iff h hr hs ha.le hx hy hc]
  constructor <;> intro <;> linarith

end Round

end RsaFormal.ForceFront.Positive
