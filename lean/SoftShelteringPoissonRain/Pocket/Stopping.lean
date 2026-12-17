import SoftShelteringPoissonRain.Pocket.Verdict

/-! # The stopping time from rational tests of the unlabelled proposal history -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

open scoped NNReal

def rainFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace Sample) :=
  ⟨fun t => rainHistory t,fun _ _ h => rainHistory_mono h,fun _ => information_le _⟩

theorem pending_adapted (z : Point) {s t : ℝ} (hst : s ≤ t) :
    MeasurableSet[rainHistory t] (pending z s) := by
  let E : Set Sky := {X | snapshot z s X ∈ (query z).A}
  have hs : earlier s ⊆ byTime t := fun p hp => (show p.2 < s from hp).le.trans hst
  have he : (fun ω => raw (arrivals t ω)) ⁻¹' E = pending z s := by
    ext ω
    simp only [E,pending,mem_preimage,mem_ofPred_eq,arrivals,raw_cut,snapshot,past,inter_assoc,
      inter_eq_self_of_subset_right hs]
  exact ⟨E,show MeasurableSet ((fun ω => raw (arrivals t ω)) ⁻¹' E) by
    rw [he]; exact pending_meas z s,he⟩

theorem decision_before (z : Point) (t : ℝ) :
    {ω | decisionAt z ω < ENNReal.ofReal t} =
      ⋃ q : ℚ, {ω | 0 ≤ q ∧ (q:ℝ) < t ∧ ω ∉ pending z q} := by
  ext ω
  rw [mem_ofPred_eq,decisionAt,firstTime,iInf_lt_iff,mem_iUnion]
  apply exists_congr
  intro q
  rw [mem_ofPred_eq]
  split
  · rename_i h
    have h₀ : 0 ≤ (q:ℝ) := by exact_mod_cast h.1
    rw [ENNReal.ofReal_lt_ofReal_iff']
    exact ⟨fun ⟨hl,_⟩ => ⟨h.1,hl,h.2⟩,fun ⟨_,hl,_⟩ => ⟨hl,h₀.trans_lt hl⟩⟩
  · rename_i h
    exact iff_of_false (not_top_lt) (fun he => h ⟨he.1,he.2.2⟩)

theorem decision_before_meas (z : Point) (t : ℝ) :
    MeasurableSet[rainHistory t] {ω | decisionAt z ω < ENNReal.ofReal t} := by
  rw [decision_before]
  apply MeasurableSet.iUnion
  intro q
  by_cases h : 0 ≤ q ∧ (q:ℝ) < t
  · simp only [h.1,h.2,true_and]
    exact (pending_adapted z h.2.le).compl
  · rw [show {ω | 0 ≤ q ∧ (q:ℝ) < t ∧ ω ∉ pending z q} = ∅ from
      eq_empty_iff_forall_notMem.mpr fun _ he => h ⟨he.1,he.2.1⟩]
    exact @MeasurableSet.empty Sample (rainHistory t)

/-- Exact stopping-time statement on the full sample space. The
right-continuation is explicit. On regular paths the inclusive raw
prefix already determines the non-strict stopping event. -/
theorem decision_stopping (z : Point) :
    IsStoppingTime rainFiltration.rightCont (decisionAt z) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  apply rainFiltration.le_rightCont t
  change MeasurableSet[rainHistory t] {ω | decisionAt z ω < (t : ℝ≥0∞)}
  rw [ENNReal.coe_nnreal_eq]
  exact decision_before_meas z _

theorem decision_by (z : Point) {t : ℝ} (ht : 0 ≤ t) :
    {ω | decisionAt z ω ≤ ENNReal.ofReal t} =ᵐ[law plane] (uncertain z t)ᶜ := by
  filter_upwards [pending_endpoints z] with ω h
  exact propext ((ENNReal.le_ofReal_iff_toReal_le h.2.1.ne ht).trans
    (not_lt.symm.trans (not_congr (h.2.2 _ ht).2.symm)))

end RsaFormal.ForceFront.Pocket
