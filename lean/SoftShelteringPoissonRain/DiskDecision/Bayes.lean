import SoftShelteringPoissonRain.Pocket.Main

/-! # Predicting final coverage with zero-one loss from the observed proposal history -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


local notation "P" => Measure.real (law plane)
variable {t : ℝ} {A : Set Sample}

/-- Predict a hit exactly on A. Every binary decision is of this form. -/
def errorRate (z : Point) (A : Set Sample) :=
  P ((A \ finalHit z) ∪ (Aᶜ ∩ finalHit z))

def lossGiven (z : Point) (t : ℝ) (A : Set Sample) (ω : Sample) :=
  if ω ∈ A then 1 - forecast z t ω else forecast z t ω

def smaller (p : ℝ) := min p (1-p)

def bayesRisk (z : Point) (t : ℝ) := ∫ ω, smaller (forecast z t ω) ∂law plane

/-- A deterministic choice of either outcome is allowed on ties. -/
def halfRule (z : Point) (t : ℝ) (tie : Bool) : Set Sample :=
  if tie then {ω | 1/2 ≤ forecast z t ω} else {ω | 1/2 < forecast z t ω}

theorem poses_le (z t) : poseInfo z t ≤ rainHistory t :=
  (information_order z t).1.trans (information_order z t).2.1

theorem halfRule_adapted (z t tie) : MeasurableSet[poseInfo z t] (halfRule z t tie) := by
  cases tie
  · exact measurableSet_lt measurable_const (forecast_adapted z t)
  · exact measurableSet_le measurable_const (forecast_adapted z t)

theorem forecast_meas (z t) : Measurable (forecast z t) :=
  (forecast_adapted z t).mono ((poses_le z t).trans (information_order z t).2.2) le_rfl

theorem forecast_integrable (z t) : Integrable (forecast z t) (law plane) := by
  refine Integrable.of_bound (forecast_meas z t).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (forecast_bounds z t ω).1]
  exact (forecast_bounds z t ω).2

theorem loss_integrable (z t) (h : MeasurableSet A) :
    Integrable (lossGiven z t A) (law plane) := by
  have hm := forecast_meas z t
  refine Integrable.of_bound (Measurable.ite h (measurable_const.sub hm) hm).aestronglyMeasurable
    1 (Eventually.of_forall fun ω => ?_)
  obtain ⟨hl,hu⟩ := forecast_bounds z t ω
  rw [Real.norm_eq_abs,abs_le,lossGiven]
  split <;> constructor <;> linarith

theorem risk_integrable (z t) :
    Integrable (fun ω => smaller (forecast z t ω)) (law plane) := by
  have hm := forecast_meas z t
  refine Integrable.of_bound (hm.min (measurable_const.sub hm)).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => ?_)
  obtain ⟨hl,hu⟩ := forecast_bounds z t ω
  rw [smaller,Real.norm_of_nonneg (le_min hl (sub_nonneg.mpr hu))]
  exact (min_le_left _ _).trans hu

theorem conditional_loss (z : Point) (ht : 0 ≤ t) (ha : MeasurableSet[rainHistory t] A) :
    errorRate z A = ∫ ω, lossGiven z t A ω ∂law plane := by
  have hm := (information_order z t).2.2 _ ha
  have hd : Disjoint (A \ finalHit z) (Aᶜ ∩ finalHit z) :=
    disjoint_left.mpr fun _ h k => k.1 h.1
  have h₁ : EqOn (lossGiven z t A) (fun ω => 1-forecast z t ω) A := fun ω h =>
    ite_eq_left h
  have h₂ : EqOn (lossGiven z t A) (forecast z t) Aᶜ := fun ω h => ite_eq_right h
  rw [errorRate,measureReal_union hd (hm.compl.inter (finalHit_meas z)),
    ← integral_add_compl hm (loss_integrable z t hm),setIntegral_congr_fun hm h₁,
    setIntegral_congr_fun hm.compl h₂,integral_sub (integrable_const _).integrableOn
      (forecast_integrable z t).integrableOn,
    history_final z ht ha,history_final z ht ha.compl,setIntegral_const,smul_eq_mul,mul_one]
  linarith only [measureReal_inter_add_sdiff (μ := law plane) (s := A) (finalHit_meas z)]

/-- Even a decision using all the rejected proposals obeys the lower bound. -/
theorem risk_lower (z : Point) (ht : 0 ≤ t) (ha : MeasurableSet[rainHistory t] A) :
    bayesRisk z t ≤ errorRate z A := by
  rw [conditional_loss z ht ha]
  refine integral_mono (risk_integrable _ _) (loss_integrable z t
    ((information_order z t).2.2 _ ha)) (fun ω => ?_)
  unfold lossGiven smaller
  split
  · exact min_le_right _ _
  · exact min_le_left _ _

theorem optimal_half (z : Point) (ht : 0 ≤ t) (tie : Bool) :
    errorRate z (halfRule z t tie) = bayesRisk z t := by
  rw [conditional_loss z ht (poses_le z t _ (halfRule_adapted _ _ _))]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  unfold lossGiven smaller
  cases tie <;> simp only [halfRule,Bool.false_eq_true,ite_false,ite_true,mem_ofPred_eq] <;>
    split
  all_goals first | exact (min_eq_right (by linarith)).symm |
    exact (min_eq_left (by linarith)).symm

/-- The minimum over any intermediate information, in particular all
proposals through t or just the accepted poses through t. -/
theorem bayes_minimum (z : Point) (ht : 0 ≤ t) {m : MeasurableSpace Sample}
    (hp : poseInfo z t ≤ m) (hm : m ≤ rainHistory t) :
    IsLeast {r | ∃ A, MeasurableSet[m] A ∧ errorRate z A = r} (bayesRisk z t) := by
  refine ⟨⟨_,hp _ (halfRule_adapted z t true),optimal_half z ht true⟩,?_⟩
  rintro r ⟨A,hA,rfl⟩
  exact risk_lower z ht (hm A hA)

theorem risk_conditional (z : Point) (ht : 0 ≤ t) :
    bayesRisk z t = ∫ ω, smaller (probabilityGiven (rainHistory t) (finalHit z) ω) ∂law plane :=
  integral_congr_ae ((forecast_law z ht (poses_le z t) le_rfl).1.mono
    fun _ he => congrArg smaller he)

end RsaFormal.ForceFront.DiskDecision
