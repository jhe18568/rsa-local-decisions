import SoftShelteringPoissonRain.Positive.Disks.Circle

/-! # Polar positions and comparison with the boundary arcs -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Round
open Real

def orbit (z : Point) (r a : ℝ) : Point := (z.1 + r*cos a,z.2 + r*sin a)

theorem orbit_dist (z : Point) {r} (hr : 0 ≤ r) (a) : euclid (orbit z r a) z = r := by
  rw [← sq_eq_sq₀ (euclid_nn _ _) hr,euclid_sq]
  simp only [orbit]
  linear_combination r^2 * sin_sq_add_cos_sq a

theorem orbit_exists (z x : Point) : ∃ a, x = orbit z (euclid x z) a := by
  let w : ℂ := (⟨x.1,x.2⟩ : ℂ) - ⟨z.1,z.2⟩
  refine ⟨w.arg,?_⟩
  have hw : euclid x z = ‖w‖ := dist_eq_norm _ _
  rw [hw]
  ext <;> simp [orbit,Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg,w]

theorem orbit_move (z : Point) (a r b : ℝ) :
    (RigidMotion2D.mk a z).apply (orbit 0 r b) = orbit z r (a+b) := by
  ext <;> simp [orbit,RigidMotion2D.apply,cos_add,sin_add] <;> ring

theorem law_cos (z : Point) (r a s b : ℝ) :
    euclid (orbit z r a) (orbit z s b) ^ 2 = r^2 + s^2 - 2*r*s*cos (a-b) := by
  rw [euclid_sq,cos_sub]
  simp only [orbit]
  linear_combination r^2 * sin_sq_add_cos_sq a + s^2 * sin_sq_add_cos_sq b

def beta (r : ℝ) := arccos (r-3/(4*r))

def window := Ioo (1/2:ℝ) (3/2)

theorem beta_range {r} (h : r ∈ window) : beta r ∈ Ico 0 π := by
  obtain ⟨h₁,h₂⟩ := h
  refine ⟨arccos_nonneg _,arccos_lt_pi.mpr ?_⟩
  rw [lt_sub_comm,div_lt_iff₀ (by linarith : 0 < 4*r)]
  nlinarith

theorem beta_cos {r} (h : r ∈ window) : cos (beta r) = r - 3/(4*r) := by
  obtain ⟨h₁,h₂⟩ := h
  apply cos_arccos
  · rw [le_sub_comm,div_le_iff₀ (by linarith : 0 < 4*r)]
    nlinarith
  · rw [sub_le_comm,le_div_iff₀ (by linarith : 0 < 4*r)]
    nlinarith

theorem arc (z : Point) {r} (h : r ∈ window) (a b : ℝ) :
    euclid (orbit z (1/2) b) (orbit z r a) ≤ 1 ↔ cos (beta r) ≤ cos (b-a) := by
  have hr : 0 < r := lt_trans (by norm_num) h.1
  rw [← sq_le_sq₀ (euclid_nn _ _) zero_le_one,law_cos,beta_cos h,← mul_le_mul_iff_of_pos_right hr]
  field_simp
  constructor <;> intro <;> linarith

theorem cap_gap {a b : ℝ} (hb : b ∈ Ico 0 π) (ha : a ∈ Icc 0 (2*π)) :
    cos a < cos b ↔ b < a ∧ a < 2*π - b := by
  have hb' : b ∈ Icc 0 π := ⟨hb.1,hb.2.le⟩
  rcases le_total a π with h|h
  · rw [strictAntiOn_cos.lt_iff_gt (show a ∈ Icc 0 π from ⟨ha.1,h⟩) hb']
    exact ⟨fun h' => ⟨h',by linarith [hb.2]⟩,And.left⟩
  · rw [← cos_two_pi_sub a,strictAntiOn_cos.lt_iff_gt
      (show 2*π-a ∈ Icc 0 π from ⟨by linarith [ha.2],by linarith⟩) hb']
    constructor
    · intro; constructor <;> linarith [hb.2]
    · intro h; linarith [h.2]

end Round

end RsaFormal.ForceFront.Positive
