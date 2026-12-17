import SoftShelteringPoissonRain.Rods.Decision

/-! # The stopping time for unmarked proposals and the terminal conditional expectation -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

open Pocket (byTime arrivals rainHistory information_le)
open scoped NNReal

variable {S : Scene} {X : Sky} {p : Atom} {t : ℝ}

theorem cut_depth (ht : p.2 ≤ t) (n : ℕ) :
    decideAt S (X ∩ byTime t) n p ↔ decideAt S X n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [decideAt,decideAt]
    apply not_congr
    exact ⟨fun ⟨q,hq,he,h⟩ => ⟨q,hq.1,he,(ih (he.1.le.trans ht)).mp h⟩,
      fun ⟨q,hq,he,h⟩ => ⟨q,⟨hq,he.1.le.trans ht⟩,he,(ih (he.1.le.trans ht)).mpr h⟩⟩

theorem cut_chosen (ht : p.2 ≤ t) : chosen S (X ∩ byTime t) p ↔ chosen S X p := by
  refine exists_congr fun n => and_congr (not_congr ?_) (cut_depth ht n)
  exact ⟨chain_mono inter_subset_left,chain_past fun _ h he => ⟨h,he.le.trans ht⟩⟩

theorem observation_cut (ω : Sample) (t) :
    observation t ω = line (raw ω) ∩ byTime t := by
  rw [observation,arrivals,raw_cut]
  ext p
  exact ⟨by rintro ⟨q,⟨⟨hq,ht⟩,hd⟩,rfl⟩; exact ⟨⟨q,⟨hq,hd⟩,rfl⟩,ht⟩,
    by rintro ⟨⟨q,⟨hq,hd⟩,rfl⟩,ht⟩; exact ⟨q,⟨⟨hq,ht⟩,hd⟩,rfl⟩⟩

def filtration : Filtration ℝ≥0 (inferInstance : MeasurableSpace Sample) :=
  ⟨fun t => history t,fun _ _ h => history_mono h,fun _ => information_le _⟩

theorem tick_adapted (a b t : ℝ) :
    MeasurableSet[history t] {ω | tick a b ω < ENNReal.ofReal t} := by
  let A := {X | ∃ p ∈ winnersAt model X, coord p ∈ Ioo a b ∧ ENNReal.ofReal p.2 < ENNReal.ofReal t}
  have he : observation t ⁻¹' A = {ω | tick a b ω < ENNReal.ofReal t} := by
    ext ω
    rw [mem_preimage,observation_cut,mem_ofPred_eq,mem_ofPred_eq,tick_lt]
    constructor
    · rintro ⟨_,⟨⟨⟨q,⟨hq,hd⟩,rfl⟩,ht⟩,hw⟩,hx,he⟩
      exact ⟨q,⟨hq,hd,(cut_chosen ht).mp hw⟩,hx,he⟩
    · rintro ⟨q,⟨hq,hd,hw⟩,hx,he⟩
      have ht := (ENNReal.ofReal_lt_ofReal_iff'.mp he).1.le
      exact ⟨pin q,⟨⟨⟨q,⟨hq,hd⟩,rfl⟩,ht⟩,(cut_chosen (p := pin q) ht).mpr hw⟩,hx,he⟩
  refine ⟨A,?_,he⟩
  change MeasurableSet (observation t ⁻¹' A)
  rw [he]
  exact measurableSet_lt (tick_meas _ _) measurable_const

theorem decision_stopping (z : ℝ) :
    IsStoppingTime filtration.rightCont (decisionAt z) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  apply filtration.le_rightCont t
  change MeasurableSet[history t] {ω | decisionAt z ω < (t:ℝ≥0∞)}
  rw [ENNReal.coe_nnreal_eq]
  simp only [decisionAt,max_lt_iff,ofPred_and]
  exact (tick_adapted _ _ _).inter (tick_adapted _ _ _)

theorem posterior (z t : ℝ) {m : MeasurableSpace Sample} (h : history t ≤ m) (hm : m ≤ rainHistory t) :
    forecast z t =ᵐ[storm] storm[(terminal z).indicator (1 : Sample → ℝ) | m] := by
  have hi : Integrable (1 : Sample → ℝ) storm := integrable_const _
  have hl := hm.trans (information_le _)
  have hf := (forecast_adapted z t).mono h le_rfl
  have hg : Integrable (forecast z t) storm :=
    @bounded_integral Sample MeasurableSpace.pi storm _ (forecast z t) (hf.mono hl le_rfl) (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩)
  apply ae_eq_condExp_of_forall_setIntegral_eq hl (hi.indicator (hit_meas z))
    (fun _ _ _ => hg.integrableOn) _ hf.stronglyMeasurable.aestronglyMeasurable
  intro B hb _
  rw [conditional z (hm B hb),setIntegral_indicator (hit_meas z)]
  simp only [Pi.one_apply,setIntegral_const,smul_eq_mul,mul_one]
  rfl

/-- The exceptional null set is allowed to depend on t and z. -/
theorem both_fates (z : ℝ) (ht : 0 ≤ t) :
    {ω | ENNReal.ofReal t < decisionAt z ω} =ᵐ[storm]
      {ω | storm[(terminal z).indicator (1 : Sample → ℝ) | history t] ω ∈ Ioo (0:ℝ) 1} := by
  filter_upwards [posterior z t le_rfl (history_sub t),decision_rule z,forecast_class z ht]
    with ω he hd hf
  exact propext ((hd _ ht).1.trans (hf.2.2.symm.trans (by rw [he])))

end RsaFormal.ForceFront.Rods
