import SoftShelteringPoissonRain.DiskDecision.Forbidden

/-! # A time-bin discount purchased from the last available site -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

/-- Lower time scale for the bin m, applied to 1+t. -/
def epoch (m : ℕ) := ((4:ℝ)^m)^8

theorem epoch_pos (m : ℕ) : 0 < epoch m := by unfold epoch; positivity

theorem epoch_power (m : ℕ) : epoch m = (2:ℝ)^(16*m) := by
  rw [epoch,show (4:ℝ) = 2^2 by norm_num,← pow_mul,← pow_mul,show 2*(m*8) = 16*m by omega]

theorem scale_double (l : ℕ) : scale (2*l) * ((2:ℝ)^l)^8 = 1 := by
  rw [scale,one_div,inv_pow,← pow_mul,show (16:ℝ) = 2^4 by norm_num,← pow_mul,
    show 4*(2*l) = l*8 by omega,inv_mul_cancel₀ (by positivity)]

theorem eighth (a b r : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hr : 1 ≤ r)
    (he : a^8 ≤ r*b^8) : a ≤ r*b := by
  rcases le_total a b with h|h
  · exact h.trans (le_mul_of_one_le_left hb.le hr)
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le h 7) ha
  apply (mul_le_mul_iff_left₀ (pow_pos hb 7)).mp
  linarith only [ht,he]

def delayFactor := 1 + 2/baseArea

theorem delay_pos : 0 < delayFactor := by
  have := baseArea_pos
  unfold delayFactor; positivity

theorem delay_cost {m l : ℕ} {t W : ℝ} (hW : 0 ≤ W) (ht : epoch m ≤ 1+t)
    (hv : baseArea*scale (2*l)*t ≤ W) :
    (4:ℝ)^m ≤ (delayFactor*2^l) * exp (W/2) := by
  have hc := baseArea_pos
  have h₁ : baseArea*t ≤ W*((2:ℝ)^l)^8 := by
    have hu := mul_le_mul_of_nonneg_right hv (pow_nonneg (by positivity : (0:ℝ) ≤ 2^l) 8)
    calc
      _ = baseArea*scale (2*l)*t*((2:ℝ)^l)^8 := by
        linear_combination -baseArea*t * (scale_double l)
      _ ≤ _ := hu
  have h₂ : epoch m ≤ (1+W/baseArea)*((2:ℝ)^l)^8 := by
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    have ha : (1:ℝ) ≤ (2^l)^8 := one_le_pow₀ (one_le_pow₀ (by norm_num))
    have hh : t ≤ W*((2:ℝ)^l)^8 / baseArea := (le_div_iff₀ hc).mpr (by linarith)
    linarith
  have h₃ := eighth ((4:ℝ)^m) ((2:ℝ)^l) (1+W/baseArea) (by positivity) (by positivity)
    (le_add_of_nonneg_right (by positivity)) h₂
  have h₄ : 1+W/baseArea ≤ delayFactor * exp (W/2) := by
    have he := add_one_le_exp (W/2)
    unfold delayFactor
    apply (mul_le_mul_iff_left₀ hc).mp
    field_simp
    nlinarith
  exact h₃.trans ((mul_le_mul_of_nonneg_right h₄ (by positivity : (0:ℝ) ≤ 2^l)).trans_eq
    (by ring))

theorem exp_discount {m l : ℕ} {t W cost : ℝ} (hW : 0 ≤ W) (ht : epoch m ≤ 1+t)
    (hv : baseArea*scale (2*l)*t ≤ W) (hc : cost ≤ W/2) :
    ENNReal.ofReal (exp (-W)) ≤
      ENNReal.ofReal delayFactor * 2^l * (4^m)⁻¹ * ENNReal.ofReal (exp (-cost)) := by
  have hh : exp (-W) ≤ delayFactor*2^l * ((4:ℝ)^m)⁻¹ * exp (-cost) := by
    rw [mul_right_comm (delayFactor * _),← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (delay_cost hW ht hv) (exp_pos _).le).trans ?_
    rw [mul_left_comm,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith))
      (mul_nonneg delay_pos.le (by positivity))
  have he := ENNReal.ofReal_le_ofReal hh
  have := delay_pos
  rwa [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul this.le,ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 4),
    ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat] at he

end RsaFormal.ForceFront.DiskDecision
