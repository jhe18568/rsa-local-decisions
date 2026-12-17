import SoftShelteringPoissonRain.DiskDecision.VoidProbe

/-! # Paying for the large-clearance alternative without conditioning on a centre -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {a h u : ℝ}

theorem voidArea_pos (ha : 0 < a) : 0 < voidArea a := by unfold voidArea; positivity

theorem slot_growth (hu : 2 ≤ u) : u^17 ≤ u^20-u := by
  have h₁ : 1 ≤ u := by linarith
  have h₂ := pow_le_pow_right₀ h₁ (by decide : 17 ≤ 19)
  have h₃ := pow_le_pow_right₀ h₁ (by decide : 1 ≤ 17)
  have hh := mul_le_mul h₂ hu (by norm_num) (pow_nonneg (by linarith : 0 ≤ u) _)
  linarith

theorem slot_end (hu : 2 ≤ u) : u ≤ u^20 := by
  simpa using pow_le_pow_right₀ (by linarith : 1 ≤ u) (by decide : 1 ≤ 20)

theorem area_scale (a : ℝ) (hu : 2 ≤ u) :
    voidArea a ^ 2 * u ≤ voidArea (a/u^4)^2 * (u^20-u) := by
  have hu' : 0 < u := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (slot_growth hu) (sq_nonneg _))
  unfold voidArea
  exact le_of_eq (by field_simp)

def wideFactor (a : ℝ) := π*5^2/(voidArea a)^2

theorem wideFactor_pos (ha : 0 < a) : 0 < wideFactor a := by
  have := voidArea_pos ha
  unfold wideFactor; positivity

theorem void_decay (ha : 0 < a) (hu : 2 ≤ u) :
    π*5^2 * exp (-(voidArea (a/u^4)*(u^20-u))) * u ≤
      voidArea (a/u^4)*wideFactor a := by
  let v := voidArea (a/u^4)
  have hp := voidArea_pos ha
  have hv : 0 < v := voidArea_pos (div_pos ha (pow_pos (by linarith : 0 < u) 4))
  have hw : u ≤ v * exp (v * (u^20-u)) / voidArea a^2 := by
    rw [le_div_iff₀ (by positivity),mul_comm u]
    refine (area_scale a hu).trans ?_
    change v^2 * _ ≤ _
    rw [sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (v*(u^20-u))]) hv.le
  change π*5^2 * exp (-(v * (u^20-u))) * u ≤ v*_
  refine (mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq ?_
  rw [exp_neg,wideFactor]
  field_simp

theorem wide_bound (z : Point) (ha : 0 < a) (hu : 2 ≤ u) :
    storm {ω | wide z (a/u^4) u (u^20) (raw ω)} * ENNReal.ofReal u ≤
      ENNReal.ofReal (wideFactor a) := by
  let h := a/u^4
  have hu' : 0 < u := by linarith
  have hh : 0 < h := by unfold h; positivity
  have hp := mul_meas_ge_le_lintegral (μ := storm)
    (measurable_measure_prodMk_left (ν := poseMeasure) (probe_joint z h u (u^20)))
    (ENNReal.ofReal (voidArea h))
  change ENNReal.ofReal (voidArea h) * storm {ω | wide z h u (u^20) (raw ω)} ≤
    ∫⁻ ω, poseMeasure (probeSet z h u (u^20) (raw ω)) ∂storm at hp
  rw [probe_integral z hh hu'.le (slot_end hu)] at hp
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (voidArea_pos hh)).ne'
    ENNReal.ofReal_ne_top).mp
  rw [← mul_assoc]
  refine (mul_le_mul_left hp _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (voidArea_pos hh).le]
  exact ENNReal.ofReal_le_ofReal (void_decay ha hu)

end RsaFormal.ForceFront.DiskDecision
