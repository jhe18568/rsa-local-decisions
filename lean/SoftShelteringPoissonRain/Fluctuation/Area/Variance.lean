import SoftShelteringPoissonRain.Fluctuation.Area.Overlap

/-! # Area, fraction and unit-area variance are three distinct readouts -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open ProbabilityTheory

def weighted (S : Scene) (T : ℝ≥0∞) (w : Point → ℝ) :=
  ∫ h, kernel S T h * w h

def unitVariance (S : Scene) (T : ℝ≥0∞) (W : Set Point) :=
  variance (mass S T W) storm / volume.real W

variable {W : Set Point}

theorem area_variance (S : Scene) (T) (hw : MeasurableSet W) (hf : volume W ≠ ∞) :
    variance (mass S T W) storm = ∫ h, kernel S T h * overlap W h :=
  (variance_pair S T hw hf).trans (overlap_formula hw hf (kernel_meas S T) (kernel_abs S T))

theorem unit_eq (S : Scene) (T) (hw : MeasurableSet W) (hp : 0 < volume.real W) :
    unitVariance S T W = weighted S T (alpha W) := by
  rw [unitVariance,area_variance S T hw (finite_ground hp),weighted]
  simp only [alpha,← mul_div_assoc,integral_div]

theorem fraction_variance (S : Scene) (T W) :
    variance (fraction S T W) storm = unitVariance S T W / volume.real W := by
  unfold fraction unitVariance
  simp only [div_eq_mul_inv,variance_mul_const,sq,mul_assoc]

theorem eq72 (S : Scene) (T) (hw : MeasurableSet W) (hp : 0 < volume.real W) :
    theta S T = 1-emptyProb S plane (ground S plane 0) T ∧ theta S T = area S * density S T ∧
    (∫ ω, mass S T W ω ∂storm) = volume.real W * theta S T ∧
    (∫ ω, fraction S T W ω ∂storm) = theta S T ∧
    variance (mass S T W) storm = volume.real W * weighted S T (alpha W) ∧
    volume.real W * variance (fraction S T W) storm = weighted S T (alpha W) := by
  refine ⟨theta_eq _ _,theta_density _ _,mass_mean _ _ (finite_ground hp),fraction_mean _ _ hp,?_,?_⟩
  · rw [← unit_eq S T hw hp,unitVariance,mul_div_cancel₀ _ hp.ne']
  · rw [fraction_variance,← unit_eq S T hw hp,mul_div_cancel₀ _ hp.ne']

theorem fraction_eq (S : Scene) (T) (hw : MeasurableSet W) (hp : 0 < volume.real W) :
    variance (fraction S T W) storm = weighted S T (alpha W) / volume.real W := by
  rw [fraction_variance,unit_eq S T hw hp]

theorem time_uniform (S : Scene) (t : ℝ) (hw : MeasurableSet W) (hp : 0 < volume.real W) :
    |unitVariance S (ENNReal.ofReal t) W - unitVariance S ⊤ W| ≤ ∫ h, discrepancy S t h := by
  have he (T) : Integrable (fun h => kernel S T h * alpha W h) :=
    (kernel_integrable S T).mul_bdd (alpha_meas hw).aestronglyMeasurable
      (c := 1) (Eventually.of_forall fun h => by
        rw [Real.norm_eq_abs,abs_of_nonneg (alpha_unit hp h).1]; exact (alpha_unit hp h).2)
  rw [unit_eq S _ hw hp,unit_eq S _ hw hp,weighted,weighted,← integral_sub (he _) (he _)]
  refine abs_integral_le_integral_abs.trans (integral_mono ((he _).sub (he _)).abs
    (discrepancy_int _ _) ?_)
  intro h
  change |kernel S (ENNReal.ofReal t) h * alpha W h - kernel S ⊤ h * alpha W h| ≤ _
  rw [← sub_mul,abs_mul,abs_of_nonneg (alpha_unit hp h).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (alpha_unit hp h).2

end RsaFormal.ForceFront.Fluctuation
