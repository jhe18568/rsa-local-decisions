import SoftShelteringPoissonRain.Pocket.ClockLaw

/-! # The per-history mean on each protected event, including unbounded mixtures -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {t : ℝ} {B : Set Sample}

/-- Layer-cake expression for the rate mixture, restricted to any
measurable history event. -/
theorem rate_layers (z : Point) (cross : Bool) (ht : 0 < t)
    (hb : MeasurableSet[rainHistory t] B) :
    (∫⁻ ω in B ∩ protection z cross t, ENNReal.ofReal (1 / openingRate z t ω) ∂law plane) =
      ∫⁻ u, law plane ((B ∩ protection z cross t) ∩
        {ω | ENNReal.ofReal (u+t) < clock z cross ω}) ∂times := by
  let A := B ∩ protection z cross t
  let μ := (law plane).restrict A
  have ha : MeasurableSet A :=
    ((information_order z t).2.2 _ hb).inter (protection_actual z cross t)
  have hr : ∀ᵐ ω ∂μ, 0 < openingRate z t ω := by
    filter_upwards [ae_restrict_mem ha,ae_restrict_of_ae (openingRate_pos z cross t)] with ω h h'
    exact h' h.2
  have hswap : Measurable (fun p : Sample × ℝ => noArrival (openingRate z t p.1) p.2) :=
    ((((openingRate_meas z t).comp measurable_fst).mul measurable_snd).neg.exp).ennreal_ofReal
  have h₁ : (∫⁻ ω, ENNReal.ofReal (1 / openingRate z t ω) ∂μ) =
      ∫⁻ u, ∫⁻ ω, noArrival (openingRate z t ω) u ∂μ ∂times := by
    rw [← lintegral_lintegral_swap hswap.aemeasurable]
    exact lintegral_congr_ae (hr.mono fun _ h => (exponential h).symm)
  rw [h₁]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hu' : t ≤ u+t := le_add_of_nonneg_left (le_of_lt hu)
  dsimp only
  rw [history_clock z cross ht hu' hb,add_sub_cancel_right]

/-- This nonnegative integral identity retains its meaning even
when averaging the finite per-history means gives infinity. -/
theorem history_clock_mean (z : Point) (cross : Bool) (ht : 0 < t)
    (hb : MeasurableSet[rainHistory t] B) :
    (∫⁻ ω in B ∩ protection z cross t, clock z cross ω - ENNReal.ofReal t ∂law plane) =
      ∫⁻ ω in B ∩ protection z cross t, ENNReal.ofReal (1 / openingRate z t ω) ∂law plane := by
  let A := B ∩ protection z cross t
  let μ := (law plane).restrict A
  let R := fun ω => clock z cross ω - ENNReal.ofReal t
  have ha : MeasurableSet A :=
    ((information_order z t).2.2 _ hb).inter (protection_actual z cross t)
  have hm : Measurable R := (clock_meas z cross).sub measurable_const
  have hf : ∀ᵐ ω ∂μ, R ω ≠ ⊤ := by
    filter_upwards [ae_restrict_mem ha,ae_restrict_of_ae (clock_finite z cross ht)] with ω h h'
    exact ne_of_lt (lt_of_le_of_lt tsub_le_self (h' h.2))
  have he : R =ᵐ[μ] fun ω => ENNReal.ofReal (R ω).toReal :=
    hf.mono fun _ h => (ENNReal.ofReal_toReal h).symm
  rw [rate_layers z cross ht hb]
  change (∫⁻ ω, R ω ∂μ) = _
  rw [lintegral_congr_ae he,lintegral_eq_lintegral_meas_lt μ
    (f := fun ω => (R ω).toReal) (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    hm.ennreal_toReal.aemeasurable]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hu' : 0 ≤ u := le_of_lt hu
  have h₂ : {ω | u < (R ω).toReal} =ᵐ[μ]
      {ω | ENNReal.ofReal (u+t) < clock z cross ω} := by
    filter_upwards [hf] with ω hh
    apply propext
    rw [← ENNReal.ofReal_lt_iff_lt_toReal hu' hh,ENNReal.ofReal_add hu' ht.le]
    exact lt_tsub_iff_right
  dsimp only
  rw [measure_congr h₂]
  unfold μ A
  rw [Measure.restrict_apply
    (measurableSet_lt measurable_const (clock_meas z cross)),inter_comm]

end RsaFormal.ForceFront.Pocket
