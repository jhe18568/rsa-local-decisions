import SoftShelteringPoissonRain.Fluctuation.Modulus.Body

/-! # The normalized average absolute directional derivative is 2/π -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Variation
open Real

theorem half_turn (a : ℝ) : (∫ θ in a..a+π, |cos θ|) = 2 := by
  have hp : Function.Periodic (fun θ => |cos θ|) π := fun θ => by simp
  rw [hp.intervalIntegral_add_eq a (-(π/2)),show -(π/2)+π = π/2 by ring]
  have he : (∫ θ in -(π/2)..π/2, |cos θ|) = ∫ θ in -(π/2)..π/2, cos θ := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith [pi_pos])]
    exact fun _ h => abs_of_nonneg (cos_nonneg_of_mem_Icc h)
  rw [he,integral_cos,sin_neg,sin_pi_div_two]
  norm_num

theorem average_cos (a : ℝ) : (∫ θ, |cos (θ+a)| ∂orientMeasure) = 2/π := by
  have hi := continuous_cos.abs
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable (μ := volume) a (a+π)) (hi.intervalIntegrable (a+π) (a+π+π))
  rw [half_turn,half_turn] at he
  rw [orientMeasure,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal two_pi_pos.le,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le two_pi_pos.le,
    intervalIntegral.integral_comp_add_right (fun θ => |cos θ|) a,
    zero_add,show 2*π+a = a+π+π by ring,← he]
  field_simp
  ring

def components (l : Point →L[ℝ] ℝ) : Point := (l (1,0),l (0,1))

def length (l : Point →L[ℝ] ℝ) := euclid (components l) 0

theorem apply_linear (l : Point →L[ℝ] ℝ) (x : Point) :
    l x = x.1*(components l).1 + x.2*(components l).2 := by
  conv_lhs => rw [show x = x.1 • ((1,0):Point) + x.2 • ((0,1):Point) by ext <;> simp]
  rw [map_add,map_smul,map_smul]
  rfl

theorem projected (l : Point →L[ℝ] ℝ) (v : Point) :
    ∃ a, ∀ θ, |l (spin θ v)| = euclid v 0 * length l * |cos (θ+a)| := by
  obtain ⟨b,hb⟩ := Round.orbit_exists 0 v
  obtain ⟨c,hc⟩ := Round.orbit_exists 0 (components l)
  refine ⟨c-b,fun θ => ?_⟩
  have he : l (spin θ v) = euclid v 0 * length l * cos (θ+(c-b)) := by
    rw [apply_linear]
    conv_lhs => rw [hb,spin,Round.orbit_move,hc]
    rw [show θ+(c-b) = c-(-θ+b) by ring,cos_sub]
    simp only [length,Round.orbit,Prod.fst_zero,Prod.snd_zero]; ring
  rw [he,abs_mul,abs_of_nonneg (show 0 ≤ euclid v 0 * length l from mul_nonneg (euclid_nn _ _) (euclid_nn _ _))]

theorem directional_le (l : Point →L[ℝ] ℝ) (v : Point) (θ) :
    |l (spin θ v)| ≤ euclid v 0 * length l := by
  obtain ⟨_,he⟩ := projected l v
  rw [he]
  exact mul_le_of_le_one_right (mul_nonneg (euclid_nn _ _) (euclid_nn _ _)) (abs_cos_le_one _)

theorem apply_le (l : Point →L[ℝ] ℝ) (v : Point) : |l v| ≤ euclid v 0 * length l := by
  simpa [spin,RigidMotion2D.apply] using directional_le l v 0

theorem average (l : Point →L[ℝ] ℝ) (v : Point) :
    (∫ θ, |l (spin θ v)| ∂orientMeasure) = (2/π * euclid v 0) * length l := by
  obtain ⟨_,he⟩ := projected l v
  simp_rw [he,integral_const_mul,average_cos]
  ring

end Variation

end RsaFormal.ForceFront.Fluctuation
