import SoftShelteringPoissonRain.Positive.Disks.PairIntegral

/-! # The exact radial integral and the two-person saturation bracket -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Round
open Disk Real
variable {S : Scene} {z : Point} {r t θ : ℝ}

theorem polar_V {f : Pose → ℝ≥0∞} (hf : Measurable f) (z : Point) (t : ℝ) :
    (∫⁻ p in (failQ z).V, f p ∂poseMeasure) =
      ∫⁻ θ, ∫⁻ r in window, ∫⁻ u in sector,
        ENNReal.ofReal r * f (θ,orbit z r (t+u)) ∂volume ∂volume ∂orientMeasure :=
  polar_on (by norm_num : (0:ℝ) ≤ 1/2) (failV_meas z)
    (fun p => by rw [failV]; exact shell_mem z _ _ p) t hf

theorem angle_ae : ∀ᵐ θ ∂orientMeasure, θ ∈ Icc 0 (2*π) :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

def innerRadial (r : ℝ) :=
  ∫⁻ s in window, ENNReal.ofReal s * (baseWeight r s * ENNReal.ofReal (width r s))

theorem integrate_second (h : S.K = K) (z : Point) (hr : r ∈ window)
    (hθ : θ ∈ Icc 0 (2*π)) (t) :
    (∫⁻ q in (failQ z).V, both S z (θ,orbit z r t) q ∂poseMeasure) =
      2 * innerRadial r := by
  have hm : Measurable (both S z (θ,orbit z r t)) :=
    (both_meas S z).comp (f := Prod.mk (θ,orbit z r t)) measurable_prodMk_left
  rw [polar_V hm z t]
  refine Eq.trans ?_ (show (∫⁻ _ : ℝ, 2 * innerRadial r ∂orientMeasure) = _ by simp)
  apply lintegral_congr_ae
  filter_upwards [angle_ae] with φ hφ
  rw [innerRadial,← lintegral_const_mul' _ _ (by finiteness)]
  apply setLIntegral_congr_fun (show MeasurableSet window from measurableSet_Ioo)
  intro s hs
  have he := setLIntegral_congr_fun (μ := volume) (f := fun a =>
    both S z (θ,orbit z r t) (φ,orbit z s (t+a))) (g := fun a =>
      if π - |a| ≤ width r s then baseWeight r s else 0) sector_meas
        (fun a ha => polar_value h hr hs ha hθ hφ)
  dsimp only
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,he,angle_integral (width_mem r s),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
  ac_rfl

def integral68 := ENNReal.ofReal (4*π) * ∫⁻ r in window, ENNReal.ofReal r * innerRadial r

theorem eq68 (h : S.K = K) (z : Point) :
    (failQ z).mass S 2 = integral68 := by
  have hm : Measurable (fun p => ∫⁻ q in (failQ z).V, both S z p q ∂poseMeasure) :=
    (both_meas S z).lintegral_prod_right
  rw [ring_integral h,polar_V hm z 0]
  refine Eq.trans ?_ (show (∫⁻ _ : ℝ, integral68 ∂orientMeasure) = _ by simp)
  apply lintegral_congr_ae
  filter_upwards [angle_ae] with θ hθ
  rw [integral68,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun (show MeasurableSet window from measurableSet_Ioo)
  intro r hr
  simp_rw [fun u => integrate_second h z hr hθ (0+u)]
  rw [setLIntegral_const,sector_mass,show 4*π = 2*(2*π) by ring]
  simp only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
  ac_rfl

theorem two_disk_interval (h : S.K = K) (z : Point) {W : Set Point} (hw : 0 < volume.real W) :
    areaMean S (law plane) W ∈
      Icc (1/4 + integral67.toReal) (1 - integral68.toReal) := by
  rw [stationary_area S z _ hw (stationary_terminal S),← ground_terminal S plane_meas,ground_eq h]
  have hu := ((bracket (setup h z) ⊤).1 2).2
  have he : minus S plane (ball z (1/2)) ⊤ z (1/2) 1 2 = integral68.toReal :=
    congrArg ENNReal.toReal (eq68 h z)
  rw [he] at hu
  refine ⟨?_,hu⟩
  have hl := second_le h z
  rw [eq67 h] at hl
  have hf : integral67 ≠ ⊤ := ((le_add_self.trans hl).trans_lt (measure_lt_top _ _)).ne
  have hx := ENNReal.toReal_mono (measure_ne_top storm _) hl
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hf,ENNReal.toReal_ofReal (by norm_num)] at hx
  exact hx

end Round

end RsaFormal.ForceFront.Positive
