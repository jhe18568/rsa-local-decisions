import SoftShelteringPoissonRain.Pocket.Layout

/-! # All fifteen separations on the full prescribed angular and radial ranges -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

private theorem cos_far {u b : ℝ} (hb : 0 ≤ b) (hl : b ≤ |u|) (hr : |u| ≤ 2*π-b) :
    cos u ≤ cos b := by
  rw [← cos_abs]
  rcases le_total |u| π with he|he
  · exact cos_le_cos_of_nonneg_of_le_pi hb he hl
  · rw [← cos_two_pi_sub]
    exact cos_le_cos_of_nonneg_of_le_pi hb (by linarith) (by linarith)

private theorem cos_same {i j : Fin 3} (h : i ≠ j) :
    cos (direction i - direction j) ≤ 0 := by
  have hl : 2*π/3 ≤ |direction i - direction j| := by
    rw [le_abs]
    unfold direction
    rcases lt_or_gt_of_ne h with h'|h'
    · have he : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i.val+1 ≤ j.val from h')
      right; nlinarith [pi_pos]
    · have he : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j.val+1 ≤ i.val from h')
      left; nlinarith [pi_pos]
  have hi : (i:ℝ) ≤ 2 := by exact_mod_cast (show i.val ≤ 2 by omega)
  have hj : (j:ℝ) ≤ 2 := by exact_mod_cast (show j.val ≤ 2 by omega)
  rw [← cos_pi_div_two]
  apply cos_far (by positivity) (by linarith [pi_pos])
  rw [abs_le]
  unfold direction
  have hi' : (0:ℝ) ≤ i.val := by positivity
  have hj' : (0:ℝ) ≤ j.val := by positivity
  constructor <;> nlinarith [pi_pos]

private theorem cos_cross (i j : Fin 3) :
    cos (direction i - middle j) ≤ 1/2 := by
  rw [← cos_pi_div_three]
  apply cos_far (by positivity)
  · rw [le_abs]
    unfold middle direction
    rcases le_or_gt i j with h|h
    · have hh : (i:ℝ) ≤ j := by exact_mod_cast (show i.val ≤ j.val from h)
      right; nlinarith [pi_pos]
    · have hh : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j.val+1 ≤ i.val from h)
      left; nlinarith [pi_pos]
  · have hi : (i:ℝ) ≤ 2 := by exact_mod_cast (show i.val ≤ 2 by omega)
    have hj : (j:ℝ) ≤ 2 := by exact_mod_cast (show j.val ≤ 2 by omega)
    have hi' : (0:ℝ) ≤ i.val := by positivity
    have hj' : (0:ℝ) ≤ j.val := by positivity
    rw [abs_le]
    unfold middle direction
    constructor <;> nlinarith [pi_pos]

private theorem perturb {a b u v c : ℝ} (hu : |u| ≤ 1/100) (hv : |v| ≤ 1/100)
    (hc : cos (a-b) ≤ c) : cos (a+u-(b+v)) ≤ c+1/50 := by
  have he := abs_cos_sub_cos_le (a+u-(b+v)) (a-b)
  rw [show a+u-(b+v)-(a-b) = u-v by ring] at he
  linarith [abs_sub u v,(abs_le.mp he).2]

private theorem separate (z : Point) {a b r s c : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hh : cos (a-b) ≤ c) (h : 1 < r^2 + s^2 - 2*r*s*c) :
    1 < euclid (orbit z r a) (orbit z s b) := by
  rw [← sq_lt_sq₀ zero_le_one (euclid_nn _ _),law_cos,one_pow]
  have h' : 0 ≤ 2*r*s := by have := zero_le_one.trans hr; have := zero_le_one.trans hs; positivity
  exact h.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left hh h') _)

namespace Valid
variable {a : Box} (h : Valid a)
include h

theorem inner_pair {i j} (hn : i ≠ j) :
    1 < euclid (layout a (inner i)) (layout a (inner j)) := by
  rw [xi,xi]
  apply separate _ h.inner_band.1 h.inner_band.1 (perturb (h.tilt i) (h.tilt j) (cos_same hn))
  nlinarith [h.inner_band.1]

theorem outer_pair {i j} (hn : i ≠ j) :
    1 < euclid (layout a (outer i)) (layout a (outer j)) := by
  rw [yi,yi]
  obtain ⟨h₁,h₂⟩ := h.outer_band i
  obtain ⟨h₃,h₄⟩ := h.outer_band j
  have hh : cos (middle i - middle j) ≤ 0 := by
    rw [middle,middle,add_sub_add_right_eq_sub]
    exact cos_same hn
  apply separate _ (by linarith : 1 ≤ guardRad a i) (by linarith : 1 ≤ guardRad a j)
    (perturb (h.angle i) (h.angle j) hh)
  nlinarith

theorem mixed (i j) : 1 < euclid (layout a (inner i)) (layout a (outer j)) := by
  rw [xi,yi]
  obtain ⟨h₁,h₂⟩ := h.inner_band
  obtain ⟨h₃,h₄⟩ := h.outer_band j
  apply separate _ h₁ (by linarith : 1 ≤ guardRad a j)
    (perturb (h.tilt i) (h.angle j) (cos_cross i j))
  nlinarith [mul_le_mul h₂ h₄ (show 0 ≤ guardRad a j by linarith) (by norm_num)]

theorem apart {i j} (hn : i ≠ j) : 1 < euclid (layout a i) (layout a j) := by
  rcases six i with ⟨k,rfl⟩|⟨k,rfl⟩ <;> rcases six j with ⟨l,rfl⟩|⟨l,rfl⟩
  · exact h.inner_pair (fun he => hn (congrArg _ he))
  · exact h.mixed _ _
  · rw [euclid_sym]; exact h.mixed _ _
  · exact h.outer_pair (fun he => hn (congrArg _ he))

end Valid

end RsaFormal.ForceFront.Pocket
