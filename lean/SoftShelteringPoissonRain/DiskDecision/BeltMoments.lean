import SoftShelteringPoissonRain.DiskDecision.BeltReport
import SoftShelteringPoissonRain.DiskDecision.RowTime
import SoftShelteringPoissonRain.DiskDecision.VolumePrices

/-! # The tilted proof specialized to the single, separated and coalescing peak tests -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


theorem one_belts : SummableBelts onePeak costs :=
  fun _ _ y => BeltEstimate.iUnion fun l => ordinary_belt (single_test _ l) y

theorem flat_belts : SummableBelts nearlyFlat costs :=
  fun _ _ y => BeltEstimate.iUnion fun l => ordinary_belt (flat_test _ l) y

theorem two_belts {δ : ℝ} (hd : 0 < δ) : SummableBelts (twoPeaks δ) costs :=
  fun _ _ y => BeltEstimate.iUnion fun l => BeltEstimate.iUnion fun m =>
    ordinary_belt (separated_test _ hd l m) y

theorem close_belts : SummableBelts closePair extraPrice :=
  fun _ _ y => BeltEstimate.iUnion fun i => auxiliary_belt (shared_tests _ i.property) y

theorem late_belts : SummableBelts latePeak costs :=
  fun _ _ y => BeltEstimate.iUnion fun l =>
    last_belt (later_tests _ l y).1 (later_tests _ l y).2

variable {α : Type} {F : (α → ℝ) → Query} {B : (α → ℝ) → ℝ≥0∞}

theorem real_moment_of (hb : ∀ w, B w ≠ ⊤) (n : ℕ) [NeZero n]
    (h : ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ w, Tiny w ε → ∀ z (R : Rule n) t,
      R.Borel → R.Local z → Measurable t → R.Records z t (F w) → moment R t ≤ C * B w) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ w, Tiny w ε → ∀ z (R : Rule n),
      R.Borel → R.Local z → R.Records z finish (F w) →
      moment R finish ≤ ENNReal.ofReal (C * (B w).toReal) := by
  obtain ⟨ε,he,C,hC,h⟩ := h
  refine ⟨ε,C.toReal+1,he,by positivity,?_⟩
  intro w hw z R hR hl hr
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal (hb w)]
  exact (h _ hw z R finish hR hl (finish_meas n) hr).trans
    (mul_le_mul_left ((ENNReal.ofReal_toReal hC).symm.le.trans
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))) _)

theorem SummableBelts.real_moment (hf : SummableBelts F B) (hb : ∀ w, B w ≠ ⊤)
    (n : ℕ) [NeZero n] :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ w, Tiny w ε → ∀ z (R : Rule n),
      R.Borel → R.Local z → R.Records z finish (F w) →
      DiskDecision.moment R finish ≤ ENNReal.ofReal (C * (B w).toReal) :=
  real_moment_of hb n (hf.moment n)

end RsaFormal.ForceFront.DiskDecision
