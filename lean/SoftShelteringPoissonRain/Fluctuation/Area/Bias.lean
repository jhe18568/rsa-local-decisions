import SoftShelteringPoissonRain.Fluctuation.Area.Weights

/-! # The finite-size bias is b³/L plus just one absolute tail -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Grid

variable {b d L : ℝ}

theorem coordinate_int (i : Point → ℝ) (hi : Continuous i) (b) :
    IntegrableOn (fun h => |i h|) (near b) :=
  hi.abs.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem first_moment (hb : 0 ≤ b) :
    (∫ h in near b, |h.1|+|h.2|) = 4*b^3 := by
  have he : (∫ x in Icc (-b) b, |x|) = b^2 := by
    rw [abs_integral (by linarith),abs_neg,abs_of_nonneg hb]; ring
  have h₁ := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := volume)
    (fun x => |x|) (fun _ => (1:ℝ)) (Icc (-b) b) (Icc (-b) b)
  have h₂ := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := volume)
    (fun _ => (1:ℝ)) (fun x => |x|) (Icc (-b) b) (Icc (-b) b)
  simp only [one_mul,mul_one,he,setIntegral_const,smul_eq_mul,
    Real.volume_real_Icc,max_eq_left (by linarith : 0 ≤ b- -b)] at h₁ h₂
  rw [integral_add (coordinate_int _ continuous_fst b) (coordinate_int _ continuous_snd b),
    near,Measure.volume_eq_prod,h₁,h₂]
  ring

def missing (z : Point) (L : ℝ) (h : Point) := 1-alpha (square z L) h

theorem missing_weight (z) (hl : 0 < L) : Weight (missing z L) := by
  have h := alpha_weight (square_meas z L) (square_pos z hl)
  exact ⟨measurable_const.sub h.meas,fun x => ⟨sub_nonneg.mpr (h.unit x).2,
    sub_le_self _ (h.unit x).1⟩⟩

theorem near_bias (S : Scene) (T) (z : Point) (hb : 0 ≤ b) (hl : 0 < L) :
    |localIntegral S T b (missing z L)| ≤ b^3/L := by
  have hi := ((coordinate_int _ continuous_fst b).add (coordinate_int _ continuous_snd b)).div_const L
  have he : (∫ h in near b, (1/4:ℝ)*((|h.1|+|h.2|)/L)) = b^3/L := by
    rw [integral_const_mul,integral_div,first_moment hb]; ring
  rw [← he,localIntegral]
  refine abs_integral_le_integral_abs.trans (setIntegral_mono_on
    ((missing_weight z hl).int S T).abs.integrableOn (hi.const_mul _) (near_meas _) ?_)
  intro h _
  simp only [abs_mul,abs_of_nonneg ((missing_weight z hl).unit h).1]
  exact mul_le_mul (kernel_abs S T h) (square_delta z h hl)
    ((missing_weight z hl).unit h).1 (by norm_num)

theorem square_bias (S : Scene) (T) (z : Point) (hd : 0 < d) (m) (hl : 0 < L) :
    |unitVariance S T (square z L) - fluct S T| ≤ (radius d m)^3/L + tail S T d m := by
  have ha := alpha_weight (square_meas z L) (square_pos z hl)
  have he : weighted S T (missing z L) = fluct S T - weighted S T (alpha (square z L)) := by
    simp only [weighted,missing,mul_sub,mul_one,fluct]
    exact integral_sub (kernel_integrable S T) (ha.int S T)
  rw [abs_sub_comm,unit_eq _ _ (square_meas _ _) (square_pos _ hl),← he]
  have h₁ := near_bias S T z (b := radius d m) (by unfold radius; positivity) hl
  have h₂ := (missing_weight z hl).far_le S T d m
  rw [weighted,← integral_add_compl (near_meas (radius d m)) ((missing_weight z hl).int S T)]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

end RsaFormal.ForceFront.Fluctuation
