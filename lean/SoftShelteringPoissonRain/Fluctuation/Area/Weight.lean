import SoftShelteringPoissonRain.Fluctuation.Area.Variance

/-! # A common near and far error calculus for windows and the infinite-plane integral -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Grid

structure Weight (w : Point → ℝ) : Prop where
  meas : Measurable w
  unit : ∀ h, w h ∈ Icc (0:ℝ) 1

variable {W : Set Point} {w : Point → ℝ} {d b : ℝ} {m : ℕ}

theorem alpha_weight (hw : MeasurableSet W) (hp : 0 < volume.real W) : Weight (alpha W) :=
  ⟨alpha_meas hw,alpha_unit hp⟩

theorem one_weight : Weight (fun _ => (1:ℝ)) :=
  ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩

def localIntegral (S : Scene) (T : ℝ≥0∞) (b : ℝ) (w : Point → ℝ) :=
  ∫ h in near b, kernel S T h * w h

namespace Weight

variable (hw : Weight w)

include hw

theorem norm_le (h) : ‖w h‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (hw.unit h).1]; exact (hw.unit h).2

theorem int (S : Scene) (T) : Integrable (fun h => kernel S T h * w h) :=
  (kernel_integrable S T).mul_bdd hw.meas.aestronglyMeasurable (Eventually.of_forall hw.norm_le)

theorem local_int {D : Set Point} (hf : volume D ≠ ∞) : IntegrableOn w D :=
  (integrableOn_const (C := (1:ℝ)) hf).mono' hw.meas.aestronglyMeasurable
    (Eventually.of_forall hw.norm_le)

theorem near_le (hb : 0 ≤ b) : (∫ h in near b, w h) ≤ 4*b^2 := by
  have h := integral_mono (hw.local_int (near_finite b)) (integrableOn_const (C := (1:ℝ))
    (near_finite b)) (fun x => (hw.unit x).2)
  simpa [near_volume hb] using h

theorem far_le (S : Scene) (T d m) :
    |∫ h in exterior d m, kernel S T h * w h| ≤ tail S T d m := by
  refine abs_integral_le_integral_abs.trans (integral_mono (hw.int S T).abs.integrableOn
    (kernel_integrable S T).abs.integrableOn ?_)
  intro h
  simp only [abs_mul,abs_of_nonneg (hw.unit h).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (hw.unit h).2

theorem truncate (S : Scene) (T d m) :
    |localIntegral S T (radius d m) w - weighted S T w| ≤ tail S T d m := by
  unfold localIntegral weighted
  rw [← integral_add_compl (near_meas (radius d m)) (hw.int S T),sub_add_cancel_left,abs_neg]
  exact hw.far_le _ _ _ _

end Weight

theorem window_near (hw : MeasurableSet W) (hp : 0 < volume.real W) (hb : 0 ≤ b) :
    (∫ h in near b, alpha W h) ≤ min (volume.real W) (4*b^2) :=
  le_min ((setIntegral_le_integral (alpha_integrable hw hp)
    (Eventually.of_forall fun x => (alpha_unit hp x).1)).trans_eq (alpha_total hw hp))
    ((alpha_weight hw hp).near_le hb)

theorem one_eq (S : Scene) (T) : weighted S T (fun _ => 1) = fluct S T := by
  simp [weighted,fluct]

end RsaFormal.ForceFront.Fluctuation
