import SoftShelteringPoissonRain.Pocket.Terminal

/-! # Both fates conditional on the full past or the accepted configuration -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {t : ℝ} {m : MeasurableSpace Sample}

def probabilityGiven (m : MeasurableSpace Sample) (E : Set Sample) :=
  (law plane)[E.indicator (1 : Sample → ℝ) | m]

def bothGiven (z : Point) (m : MeasurableSpace Sample) :=
  {ω | 0 < probabilityGiven m (finalHit z) ω ∧ 0 < probabilityGiven m (finalHit z)ᶜ ω}

/-- The same version works for the actual rain history, the accepted
history, and the record that retains only accepted poses. -/
theorem forecast_law (z : Point) (ht : 0 ≤ t) (hp : poseInfo z t ≤ m) (hm : m ≤ rainHistory t) :
    forecast z t =ᵐ[law plane] probabilityGiven m (finalHit z) ∧
    (fun ω => 1 - forecast z t ω) =ᵐ[law plane] probabilityGiven m (finalHit z)ᶜ := by
  have h := hm.trans (information_order z t).2.2
  have hi : Integrable (1 : Sample → ℝ) (law plane) := integrable_const _
  have hf := hi.indicator (finalHit_meas z)
  have ha := (forecast_adapted z t).mono hp le_rfl
  have hg : Integrable (forecast z t) (law plane) := by
    refine Integrable.of_bound (ha.mono h le_rfl).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => ?_)
    obtain ⟨h₁,h₂⟩ := forecast_bounds z t ω
    rwa [Real.norm_eq_abs,abs_of_nonneg h₁]
  have he : forecast z t =ᵐ[law plane] probabilityGiven m (finalHit z) := by
    apply ae_eq_condExp_of_forall_setIntegral_eq h hf (fun _ _ _ => hg.integrableOn)
      _ ha.stronglyMeasurable.aestronglyMeasurable
    intro B hb _
    rw [history_final z ht (hm B hb),setIntegral_indicator (finalHit_meas z)]
    simp only [Pi.one_apply,setIntegral_const,smul_eq_mul,mul_one]
  refine ⟨he,?_⟩
  rw [probabilityGiven,indicator_compl]
  refine EventuallyEq.trans ?_ (condExp_sub hi hf m).symm
  rw [show (law plane)[(1 : Sample → ℝ) | m] = 1 from condExp_const h (1:ℝ)]
  exact he.mono fun _ hh => congrArg (1 - ·) hh

theorem bothGiven_meas (z : Point) (m : MeasurableSpace Sample) :
    MeasurableSet[m] (bothGiven z m) := by
  have h (E : Set Sample) : Measurable[m] (probabilityGiven m E) :=
    stronglyMeasurable_condExp.measurable
  exact (measurableSet_lt measurable_const (h (finalHit z))).inter
    (measurableSet_lt measurable_const (h (finalHit z)ᶜ))

theorem bothGiven_eq (z : Point) (ht : 0 ≤ t) (hp : poseInfo z t ≤ m) (hm : m ≤ rainHistory t) :
    bothGiven z m =ᵐ[law plane] uncertain z t := by
  obtain ⟨h₁,h₂⟩ := forecast_law z ht hp hm
  filter_upwards [h₁,h₂] with ω hh hh'
  exact propext (by
    simp only [bothGiven,uncertain,mem_ofPred_eq,mem_Ioo,← hh,← hh',sub_pos])

theorem uncertain_ae (z : Point) (ht : 0 ≤ t) :
    uncertain z t =ᵐ[law plane] pending z t := by
  filter_upwards [regular (arena z) plane_meas,through_ae z t] with ω hr he
  exact propext ((classify_forecast hr ht).2.2.trans (by rw [he]; rfl))

theorem both_given_history (z : Point) (ht : 0 ≤ t) :
    bothGiven z (rainHistory t) =ᵐ[law plane] pending z t ∧
    bothGiven z (winningHistory z t) =ᵐ[law plane] pending z t ∧
    bothGiven z (poseInfo z t) =ᵐ[law plane] pending z t := by
  obtain ⟨h₁,h₂,_⟩ := information_order z t
  have he := uncertain_ae z ht
  exact ⟨(bothGiven_eq z ht (h₁.trans h₂) le_rfl).trans he,
    (bothGiven_eq z ht h₁ h₂).trans he,(bothGiven_eq z ht le_rfl (h₁.trans h₂)).trans he⟩

end RsaFormal.ForceFront.Pocket
