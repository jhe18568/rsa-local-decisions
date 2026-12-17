import SoftShelteringPoissonRain.DiskDecision.Worlds

/-! # Binary predictions, all equality cases for the minimum, and two simulated terminal bits -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


local notation "P" => Measure.real (law plane)
variable {t : ℝ} {d : Sample → Bool}

def truth (z : Point) (ω : Sample) : Bool := decide (ω ∈ finalHit z)

theorem truth_meas (z) : Measurable (truth z) := by
  apply measurable_to_bool
  change MeasurableSet {ω | decide (ω ∈ finalHit z) = true}
  simp only [decide_eq_true_eq,ofPred_mem_eq]
  exact finalHit_meas z

theorem truth_iff (z ω) : truth z ω = true ↔ tau z ω < ⊤ := decide_eq_true_iff

def binaryError (z : Point) (d : Sample → Bool) := P {ω | d ω ≠ truth z ω}

theorem binary_error (z d) : binaryError z d = errorRate z (d ⁻¹' {true}) := by
  apply congrArg (Measure.real (law plane))
  ext ω
  cases h : d ω <;> simp [truth,h]

theorem binary_lower (z) (ht : 0 ≤ t) (hd : Measurable[rainHistory t] d) :
    bayesRisk z t ≤ binaryError z d := by
  rw [binary_error]
  exact risk_lower z ht ((measurableSet_singleton _).preimage hd)

/-- Even on a tie with positive probability, an arbitrary measurable
decision on the tie set is optimal. Conversely, an optimal rule must
agree with the strict threshold wherever the forecast is not one half. -/
theorem binary_optimal_iff (z) (ht : 0 ≤ t) (hd : Measurable[rainHistory t] d) :
    binaryError z d = bayesRisk z t ↔
      ∀ᵐ ω ∂law plane, (d ω = true → 1/2 ≤ forecast z t ω) ∧
        (d ω = false → forecast z t ω ≤ 1/2) := by
  let A := d ⁻¹' {true}
  have ha : MeasurableSet[rainHistory t] A := (measurableSet_singleton true).preimage hd
  let f := fun ω => lossGiven z t A ω - smaller (forecast z t ω)
  have hf : 0 ≤ f := by
    intro ω
    apply sub_nonneg.mpr
    unfold lossGiven smaller
    split
    · exact min_le_right _ _
    · exact min_le_left _ _
  have hi := loss_integrable z t ((information_order z t).2.2 _ ha)
  have hj := risk_integrable z t
  have he : ∫ ω, f ω ∂law plane = binaryError z d - bayesRisk z t := by
    rw [binary_error,conditional_loss z ht ha,bayesRisk,← integral_sub hi hj]
  rw [← sub_eq_zero,← he,integral_eq_zero_iff_of_nonneg hf (hi.sub hj)]
  apply eventually_congr
  filter_upwards with ω
  change lossGiven z t A ω - smaller (forecast z t ω) = 0 ↔ _
  rw [sub_eq_zero,eq_comm]
  cases h : d ω <;> simp [lossGiven,A,h,smaller] <;>
    constructor <;> intro <;> linarith

def binaryThreshold (z : Point) (t : ℝ) (tie : Sample → Bool) (ω : Sample) :=
  if forecast z t ω = 1/2 then tie ω else decide (1/2 < forecast z t ω)

variable {m : MeasurableSpace Sample}

theorem threshold_meas (z) (hp : poseInfo z t ≤ m) (hd : Measurable[m] d) :
    Measurable[m] (binaryThreshold z t d) := by
  have h := (forecast_adapted z t).mono hp le_rfl
  apply Measurable.ite (measurableSet_eq_fun h measurable_const) hd
  apply measurable_to_bool
  change MeasurableSet[m] {ω | decide (1/2 < forecast z t ω) = true}
  simp only [decide_eq_true_eq]
  exact measurableSet_lt measurable_const h

theorem threshold_optimal (z) (ht : 0 ≤ t) (hd : Measurable[rainHistory t] d) :
    binaryError z (binaryThreshold z t d) = bayesRisk z t := by
  apply (binary_optimal_iff z ht (threshold_meas z (poses_le z t) hd)).mpr
  filter_upwards with ω
  rcases lt_trichotomy (forecast z t ω) (1/2) with h|h|h
  · rw [binaryThreshold,ite_eq_right h.ne,decide_eq_false h.not_gt]
    exact ⟨by simp,fun _ => h.le⟩
  · simp [binaryThreshold,h]
  · rw [binaryThreshold,ite_eq_right h.ne',decide_eq_true h]
    exact ⟨fun _ => h.le,by simp⟩

theorem binary_minimum (z) (ht : 0 ≤ t) (hp : poseInfo z t ≤ m) (hm : m ≤ rainHistory t) :
    IsLeast {r | ∃ d : Sample → Bool, Measurable[m] d ∧ binaryError z d = r}
      (bayesRisk z t) := by
  refine ⟨⟨_,threshold_meas z hp (measurable_const (a := false)),
    threshold_optimal z ht measurable_const⟩,?_⟩
  rintro _ ⟨d,hd,rfl⟩
  exact binary_lower z ht (hd.mono hm le_rfl)

theorem opposite_bits (z t) :
    disagreement z t = coupled.real {w | truth z (world t true w) ≠ truth z (world t false w)} := by
  refine congrArg (Measure.real coupled) (Set.ext fun w => ?_)
  rw [different_iff,mem_ofPred_eq]
  simp [truth]

theorem disagreement_conditional (z : Point) (ht : 0 ≤ t) :
    disagreement z t = 2 * ∫ ω, (probabilityGiven (rainHistory t) (finalHit z) ω) *
      (1-probabilityGiven (rainHistory t) (finalHit z) ω) ∂law plane := by
  rw [disagreement_formula z ht]
  apply congrArg (fun x : ℝ => 2*x)
  refine integral_congr_ae ?_
  filter_upwards [(forecast_law z ht (poses_le z t) le_rfl).1] with ω he
  rw [he]

end RsaFormal.ForceFront.DiskDecision
