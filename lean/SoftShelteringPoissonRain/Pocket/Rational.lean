import SoftShelteringPoissonRain.Pocket.Stopping

/-! # A version-independent reading of the first decision on rational times -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

/-- Q q records indecision, with either convention for the endpoint. -/
def rationalDecision (Q : ℚ → Set Sample) (ω : Sample) :=
  ⨅ q : ℚ, if 0 ≤ q ∧ ω ∉ Q q then ENNReal.ofReal (q : ℝ) else ⊤

theorem rational_meas {Q : ℚ → Set Sample} (h : ∀ q, MeasurableSet (Q q)) :
    Measurable (rationalDecision Q) :=
  Measurable.iInf fun q : ℚ => Measurable.ite
    (measurable_const.and (h q).compl.mem).setOf measurable_const measurable_const

theorem rational_invariant (z : Point) {Q : ℚ → Set Sample}
    (h : ∀ q : ℚ, 0 ≤ q → Q q =ᵐ[law plane] pending z q) :
    rationalDecision Q =ᵐ[law plane] decisionAt z := by
  have hh (q : ℚ) : ∀ᵐ ω ∂law plane, 0 ≤ q → (ω ∈ Q q ↔ ω ∈ pending z q) := by
    by_cases hq : 0 ≤ q
    · exact (h q hq).mono fun _ he _ => iff_of_eq he
    · exact Eventually.of_forall fun _ he => (hq he).elim
  filter_upwards [ae_all_iff.mpr hh] with ω hw
  refine iInf_congr fun q => ?_
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact (h₂ ⟨h₁.1,fun hp => h₁.2 ((hw q h₁.1).mpr hp)⟩).elim
  · exact (h₁ ⟨h₂.1,fun hp => h₂.2 ((hw q h₂.1).mp hp)⟩).elim
  · rfl

theorem rational_conditional (z : Point) :
    Measurable (rationalDecision fun q => bothGiven z (rainHistory q)) ∧
    rationalDecision (fun q => bothGiven z (rainHistory q)) =ᵐ[law plane] decisionAt z ∧
    rationalDecision (fun q => bothGiven z (winningHistory z q)) =ᵐ[law plane] decisionAt z ∧
    rationalDecision (fun q => bothGiven z (poseInfo z q)) =ᵐ[law plane] decisionAt z := by
  refine ⟨rational_meas (fun q =>
    (information_order z q).2.2 _ (bothGiven_meas z (rainHistory q))),?_,?_,?_⟩
  · exact rational_invariant z fun q hq =>
      (both_given_history z (by exact_mod_cast hq : 0 ≤ (q:ℝ))).1
  · exact rational_invariant z fun q hq =>
      (both_given_history z (by exact_mod_cast hq : 0 ≤ (q:ℝ))).2.1
  · exact rational_invariant z fun q hq =>
      (both_given_history z (by exact_mod_cast hq : 0 ≤ (q:ℝ))).2.2

end RsaFormal.ForceFront.Pocket
