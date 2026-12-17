import SoftShelteringPoissonRain.Pocket.Jacobian
import SoftShelteringPoissonRain.Pocket.ClockMean

/-! # From the full Jacobian to the probability of each aperture family -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {t H : ℝ} {S : Set Box}

theorem layout_volume (hm : MeasurableSet S) (hs : S ⊆ {a | Valid a}) :
    volume (layout '' S) = ∫⁻ a in S, ENNReal.ofReal |(fderiv ℝ layout a).det| :=
  (lintegral_abs_det_fderiv_eq_addHaar_image volume hm
    (fun a _ => (layout_differentiable a).hasFDerivAt.hasFDerivWithinAt)
    (layout_inj.mono hs)).symm

theorem jacobian_volume (hm : MeasurableSet S) (hs : S ⊆ {a | Valid a}) :
    ENNReal.ofReal (9/2) * volume S ≤ volume (layout '' S) ∧
    volume (layout '' S) ≤ ENNReal.ofReal 7 * volume S := by
  rw [layout_volume hm hs,← setLIntegral_const,← setLIntegral_const]
  exact ⟨setLIntegral_mono' hm fun _ h =>
    ENNReal.ofReal_le_ofReal (chart_jacobian (hs h)).2.1.le,
    setLIntegral_mono' hm fun _ h =>
      ENNReal.ofReal_le_ofReal (chart_jacobian (hs h)).2.2.le⟩

def jacobianFactor (t : ℝ) := density t * ENNReal.ofReal (9/2) * fixedScale

theorem jacobianFactor_real (ht : 0 < t) :
    (jacobianFactor t).toReal = exp (-(9*π*t)) * t^6 / (160*50^9) := by
  unfold jacobianFactor density fixedScale
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_div,
    ENNReal.toReal_pow,ENNReal.toReal_pow,ENNReal.toReal_ofReal ht.le,
    ENNReal.toReal_ofReal (exp_pos _).le,ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num),ENNReal.toReal_ofNat]
  ring

theorem jacobianFactor_pos (ht : 0 < t) : 0 < (jacobianFactor t).toReal := by
  rw [jacobianFactor_real ht]
  positivity

theorem chart_mass (z : Point) (cross : Bool) (hH : H ∈ Ioc (0:ℝ) (1/48)) :
    volume (chart z cross H) = fixedScale * ENNReal.ofReal (factor cross * H ^ power cross) := by
  have he := mixture_box z cross hH.2 (f := fun _ => 1) measurable_const
  simp_rw [setLIntegral_const,one_mul,weight_integral cross hH.1] at he
  exact he

/-- In the full plane specify only the first cylinder. The center
domain accounts for one additional power of H in the crossing case. -/
theorem early_mass (z : Point) (cross : Bool) (ht : 0 < t) (hH : H ∈ Ioc (0:ℝ) (1/48)) :
    let E := {ω | sixOnly (layout '' chart z cross H) z t (raw ω)}
    let M := ENNReal.ofReal (factor cross * H ^ power cross)
    jacobianFactor t * M ≤ law plane E ∧
      law plane E ≤ density t * ENNReal.ofReal 7 * fixedScale * M := by
  have hv : chart z cross H ⊆ {a | Valid a} := fun _ h => chart_valid hH.2 h
  have hm := chart_meas z cross H
  obtain ⟨hl,hu⟩ := jacobian_volume hm hv
  dsimp only
  rw [plane_law,cylinder_law (layout_meas hm hv) (placed hH.2 z cross) ht,
    jacobianFactor,mul_assoc,mul_assoc,mul_assoc,mul_assoc,← chart_mass z cross hH]
  exact ⟨mul_le_mul_right hl _,mul_le_mul_right hu _⟩

end RsaFormal.ForceFront.Pocket
