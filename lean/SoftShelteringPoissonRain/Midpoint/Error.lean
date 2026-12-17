import SoftShelteringPoissonRain.Midpoint.Mass
import SoftShelteringPoissonRain.Front.Sweep

/-! # Midpoint error for position-only events under chronological RSA

The unit-rate rain is not discretised. The tensor rule is used only for
the accepted times in the factorial expansion of the output distribution.
The finite-window theorem allows arbitrary measurable symmetric collisions.
-/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Midpoint
open Window

variable {P : Type*} [MeasurableSpace P] (W : Window P)
    {l : Cells} {h : ℝ} {A : Set (Cloud P)}

private theorem boundary_layer_integrable (k : ℕ) :
    Integrable (fun v => boundary W ⟨k,v⟩) (iidArray W.spacetime k) :=
  integrable_finsetSum (f := cost W (excluded W) (layer W univ)) Finset.univ fun i _ =>
    bounded_integrable (cost_meas (excluded_meas W) (layer_meas W MeasurableSet.univ) i)
      (cost_bounds (excluded_bounds W) (layer_bounds W univ) i)

variable [Inhabited P]

theorem boundary_series :
    (∑' k, ENNReal.ofReal (1 / (k.factorial : ℝ)) *
      ENNReal.ofReal (∫ v, boundary W ⟨k,v⟩ ∂iidArray W.spacetime k)) =
      ENNReal.ofReal (∫ p, excluded W p ∂W.μ) := by
  rw [← boundary_total W, tables_integral _ (boundary_meas W).ennreal_ofReal]
  congr 1
  funext k
  rw [ofReal_integral_eq_lintegral_ofReal (boundary_layer_integrable W k)
    (Filter.Eventually.of_forall fun _ => boundary_nonneg W _)]

/-- Sum the nonnegative stratum estimates. Mecke at the lower time face
has already taken care of the multiplicity k and of all remaining rows. -/
theorem defect (hl : Mesh h 0 W.T l) :
    1 - Z W l ≤ h^2/8 * ∫ p, excluded W p ∂W.μ := by
  have hn : 0 ≤ ∫ p, excluded W p ∂W.μ :=
    integral_nonneg fun p => (excluded_bounds W p).1
  have hc : 0 ≤ h^2/8 := by positivity
  have hz : 0 ≤ Z W l := mass_nonneg W _ _
  rw [sub_le_iff_le_add',← exact_total W]
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg hz (mul_nonneg hc hn))).mp
  rw [ENNReal.ofReal_add hz (mul_nonneg hc hn), ENNReal.ofReal_mul hc,
    ← boundary_series W, Z,Q,mass_series W _ MeasurableSet.univ,
    mass_series W _ MeasurableSet.univ,← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun k => ?_
  have ht := (layer_error W MeasurableSet.univ hl k).2
  have hm : 0 ≤ ∫ v, layer W univ v ∂iidArray (W.μ.prod (nodes l)) k :=
    integral_nonneg fun v => (layer_bounds W univ v).1
  have hb : 0 ≤ ∫ v, boundary W ⟨k,v⟩ ∂iidArray W.spacetime k :=
    integral_nonneg fun _ => boundary_nonneg W _
  rw [mul_left_comm (ENNReal.ofReal (h^2/8)), ← mul_add,
    ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add hm (mul_nonneg hc hb)]
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp ht)) bot_le

/-- Full unnormalised estimate. No symmetry of A is needed, so in
particular all measurable permutation-invariant position events qualify. -/
theorem midpoint_bound (hl : Mesh h 0 W.T l) (hA : MeasurableSet A) :
    0 ≤ probability W A - Q W l A ∧
    probability W A - Q W l A ≤ 1 - Z W l ∧
    1 - Z W l ≤ h^2/8 * ∫ p, W.μ.real {q | W.C.hit q p} ∂W.μ :=
  ⟨(event_gap W hl hA).1,(event_gap W hl hA).2,defect W hl⟩

/-- After normalising, the one-sided sign is no longer asserted. The
same missing total mass still bounds the absolute error on every event. -/
theorem normalized (hl : Mesh h 0 W.T l) (hA : MeasurableSet A) :
    0 < Z W l ∧ Z W l ≤ 1 ∧
    |probability W A - Q W l A / Z W l| ≤ 1 - Z W l := by
  have hz := positive_total W l
  have he := event_gap W hl hA
  have hd := he.1.trans he.2
  have hqa : Q W l A + Q W l Aᶜ = Z W l := mass_compl W (nodes l) hA
  have h₀ : 0 ≤ Q W l A := mass_nonneg W _ _
  have h₁ : Q W l A ≤ Z W l := le_trans (le_add_of_nonneg_right (mass_nonneg W _ _)) hqa.le
  have hq := div_nonneg h₀ hz.le
  have hu := (div_le_one hz).mpr h₁
  have ha := mul_nonneg hd hq
  have hb := mul_le_of_le_one_right hd hu
  rw [sub_mul,one_mul,mul_div_cancel₀ _ hz.ne'] at ha hb
  exact ⟨hz,sub_nonneg.mp hd,abs_le.mpr
    ⟨by linarith only [hb,he.1],by linarith only [ha,he.2]⟩⟩

end RsaFormal.ForceFront.Midpoint

namespace RsaFormal.ForceFront.Scene
open Midpoint

/-- Rigid bodies, actual interior conflict, and the proposal intensity
restricted to F. The exact event is read on the output of `rsa`. -/
theorem midpoint_error_bound (S : Scene) {h : ℝ} {l : Cells} (hl : Mesh h 0 S.T l)
    {A : Set (Cloud Pose)} (hA : MeasurableSet A) :
    let prob := (process S.window.spacetime).real {a | poses (S.rsa a) ∈ A}
    let approx := Q S.window l A
    let total := Z S.window l
    (0 ≤ prob - approx ∧ prob - approx ≤ 1 - total ∧
      1 - total ≤ h^2/8 * ∫ p, S.window.μ.real {q | S.collide q p} ∂S.window.μ) ∧
    (0 < total ∧ total ≤ 1 ∧ |prob - approx / total| ≤ 1 - total) :=
  ⟨midpoint_bound S.window hl hA,normalized S.window hl hA⟩

end RsaFormal.ForceFront.Scene
