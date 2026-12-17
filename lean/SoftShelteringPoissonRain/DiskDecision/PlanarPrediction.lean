import SoftShelteringPoissonRain.DiskDecision.Centers

/-! # The projected past, its optimal decisions, and conditional independence -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {t : ℝ} {m : MeasurableSpace Sample}

/-- Every information layer from the accepted center set through the
entire marked history gives the same forecast, including the history of
unmarked proposals with their times and with all rejections retained. -/
theorem center_law (z) (ht : 0 ≤ t) (hp : centerInfo z t ≤ m) (hm : m ≤ rainHistory t) :
    centerForecast z t =ᵐ[law plane] probabilityGiven m (finalHit z) ∧
    (fun ω => 1 - centerForecast z t ω) =ᵐ[law plane] probabilityGiven m (finalHit z)ᶜ := by
  have h := hm.trans (information_order z t).2.2
  have hi : Integrable (1 : Sample → ℝ) (law plane) := integrable_const _
  have hf := hi.indicator (finalHit_meas z)
  have ha := (centerForecast_adapted z t).mono hp le_rfl
  have he := centerForecast_eq z t
  have hg := (forecast_integrable z t).congr he.symm
  have hh : centerForecast z t =ᵐ[law plane] probabilityGiven m (finalHit z) := by
    apply ae_eq_condExp_of_forall_setIntegral_eq h hf (fun _ _ _ => hg.integrableOn) _
      ha.stronglyMeasurable.aestronglyMeasurable
    intro B hb _
    rw [integral_congr_ae (ae_restrict_of_ae he),history_final z ht (hm B hb),
      setIntegral_indicator (finalHit_meas z)]
    simp only [Pi.one_apply,setIntegral_const,smul_eq_mul,mul_one]
  refine ⟨hh,?_⟩
  rw [probabilityGiven,indicator_compl]
  refine EventuallyEq.trans ?_ (condExp_sub hi hf m).symm
  rw [show (law plane)[(1 : Sample → ℝ) | m] = 1 from condExp_const h (1:ℝ)]
  exact hh.mono fun _ hx => congrArg (1 - ·) hx

theorem planar_decision (z) (ht : 0 ≤ t) :
    {ω | ENNReal.ofReal t < decisionAt z ω} =ᵐ[law plane] bothGiven z (planarHistory t) := by
  obtain ⟨_,h₁,h₂⟩ := center_order z t
  obtain ⟨ha,hb⟩ := center_law z ht h₁ h₂
  refine (decision_event z ht).trans ((uncertain_ae z ht).symm.trans ?_)
  filter_upwards [ha,hb,centerForecast_eq z t] with ω h h' he
  exact propext (by simp only [bothGiven,uncertain,mem_ofPred_eq,mem_Ioo,← h,← h',he,sub_pos])

def centersHalf (z : Point) (t : ℝ) (tie : Bool) (ω : Sample) :=
  binaryThreshold z t (fun _ => tie) (zeroed ω)

theorem centersHalf_meas (z t tie) : Measurable[centerInfo z t] (centersHalf z t tie) := by
  have hm := centerForecast_adapted z t
  change Measurable[centerInfo z t] (fun ω => if centerForecast z t ω = 1/2 then
    tie else decide (1/2 < centerForecast z t ω))
  apply Measurable.ite (measurableSet_eq_fun hm measurable_const) measurable_const
  apply measurable_to_bool
  change MeasurableSet[centerInfo z t] {ω | decide (1/2 < centerForecast z t ω) = true}
  simp only [decide_eq_true_eq]
  exact measurableSet_lt measurable_const hm

theorem centersHalf_optimal (z) (ht : 0 ≤ t) (tie) :
    binaryError z (centersHalf z t tie) = bayesRisk z t := by
  refine Eq.trans ?_ (threshold_optimal z ht (measurable_const (a := tie)))
  apply measureReal_congr
  filter_upwards [centerForecast_eq z t] with ω he
  change forecast z t (zeroed ω) = _ at he
  simp only [centersHalf,binaryThreshold,he]

theorem centered_minimum (z) (ht : 0 ≤ t) (hp : centerInfo z t ≤ m) (hm : m ≤ rainHistory t) :
    IsLeast {r | ∃ d : Sample → Bool, Measurable[m] d ∧ binaryError z d = r}
      (bayesRisk z t) := by
  refine ⟨⟨_,(centersHalf_meas z t true).mono hp le_rfl,centersHalf_optimal z ht true⟩,?_⟩
  rintro _ ⟨d,hd,rfl⟩
  exact binary_lower z ht (hd.mono hm le_rfl)

theorem planar_law (z) (ht : 0 ≤ t) :
    forecast z t =ᵐ[law plane] probabilityGiven (planarHistory t) (finalHit z) :=
  (centerForecast_eq z t).symm.trans
    (center_law z ht (center_order z t).2.1 (center_order z t).2.2).1

theorem planar_joint (z : Point) (ht : 0 ≤ t) {B : Set Sample}
    (hb : MeasurableSet[planarHistory t] B) (a b : Bool) :
    coupled.real ((Prod.fst ⁻¹' B) ∩ jointFate z t a b) =
      ∫ x in B, bernoulliMass a (probabilityGiven (planarHistory t) (finalHit z) x) *
        bernoulliMass b (probabilityGiven (planarHistory t) (finalHit z) x) ∂law plane := by
  rw [joint_history z ht ((center_order z t).2.2 B hb)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (planar_law z ht)] with ω he
  rw [he]

theorem planar_minimum (z) (ht : 0 ≤ t) :
    IsLeast {r | ∃ d : Sample → Bool, Measurable[planarHistory t] d ∧ binaryError z d = r}
      (bayesRisk z t) ∧
    bayesRisk z t = ∫ ω, smaller (probabilityGiven (planarHistory t) (finalHit z) ω) ∂law plane ∧
    disagreement z t = 2 * ∫ ω, (probabilityGiven (planarHistory t) (finalHit z) ω) *
      (1-probabilityGiven (planarHistory t) (finalHit z) ω) ∂law plane := by
  obtain ⟨_,h₁,h₂⟩ := center_order z t
  refine ⟨centered_minimum z ht h₁ h₂,integral_congr_ae ((planar_law z ht).mono
    fun _ h => congrArg smaller h),?_⟩
  rw [disagreement_formula z ht]
  refine congrArg (fun x : ℝ => 2*x) (integral_congr_ae ?_)
  filter_upwards [planar_law z ht] with ω he
  rw [he]

end RsaFormal.ForceFront.DiskDecision
