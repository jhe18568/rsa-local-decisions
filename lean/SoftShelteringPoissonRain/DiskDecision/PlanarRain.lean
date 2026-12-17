import SoftShelteringPoissonRain.DiskDecision.PlanarPrediction
import SoftShelteringPoissonRain.Projected.Poisson

/-! # The unmarked plane rain and its natural right-continuous stopping time -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


open scoped NNReal

theorem planar_counts :
    Projected.PoissonCounts (law plane) planarIntensity (fun ω => planeTrace (raw ω)) := by
  have h : MeasurePreserving eraseAngle (base.restrict univ) planarIntensity := by
    rw [Measure.restrict_univ,base,intensity,ambient,← Measure.prod_restrict,Measure.restrict_univ]
    exact measurePreserving_snd.prod (MeasurePreserving.id _)
  rw [plane_law]
  simpa only [inter_univ,planeTrace] using
    Projected.poisson_projection MeasurableSet.univ h (fun _ hd => erase_injective hd)

def planarRecord (t : ℝ) (ω : Sample) := planeTrace (raw (arrivals t ω))

theorem planarRecord_eq (t ω) :
    planarRecord t ω = planeTrace (raw ω) ∩ {q | q.2 ≤ t} := by
  rw [planarRecord,arrivals,raw_cut]
  exact image_inter_preimage eraseAngle (raw ω) {q | q.2 ≤ t}

theorem planar_mono : Monotone planarHistory := by
  intro s t h
  have hs : {q : Drop | q.2 ≤ s} ⊆ {q | q.2 ≤ t} := fun _ hq => hq.trans h
  have he : planarRecord s =
      (fun X : Set Drop => X ∩ {q | q.2 ≤ s}) ∘ planarRecord t := by
    funext ω
    rw [planarRecord_eq,Function.comp_apply,planarRecord_eq,inter_assoc,
      inter_eq_self_of_subset_right hs]
  change information (planarRecord s) ≤ information (planarRecord t)
  rw [he]
  exact forget_info _ _

def planarFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace Sample) :=
  ⟨fun t => planarHistory t,fun _ _ h => planar_mono h,fun _ => information_le _⟩

def planarTime (z : Point) := rationalDecision (fun q => bothGiven z (planarHistory q))

theorem planarTime_eq (z) : planarTime z =ᵐ[law plane] decisionAt z := by
  refine rational_invariant z fun q hq => ?_
  have ht : 0 ≤ (q:ℝ) := by exact_mod_cast hq
  exact (planar_decision z ht).symm.trans (decision_event z ht)

theorem planarTime_meas (z) : Measurable (planarTime z) :=
  rational_meas fun q => information_le _ _ (bothGiven_meas z (planarHistory q))

theorem planar_before (z t) :
    {ω | planarTime z ω < ENNReal.ofReal t} =
      ⋃ q : ℚ, {ω | 0 ≤ q ∧ (q:ℝ) < t ∧ ω ∉ bothGiven z (planarHistory q)} := by
  ext ω
  rw [mem_ofPred_eq,planarTime,rationalDecision,iInf_lt_iff,mem_iUnion]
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

theorem planar_stopping (z) : IsStoppingTime planarFiltration.rightCont (planarTime z) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  apply planarFiltration.le_rightCont t
  change MeasurableSet[planarHistory t] {ω | planarTime z ω < (t:ℝ≥0∞)}
  rw [ENNReal.coe_nnreal_eq,planar_before]
  apply MeasurableSet.iUnion
  intro q
  by_cases h : 0 ≤ q ∧ (q:ℝ) < t
  · simp only [h.1,h.2,true_and]
    exact planar_mono h.2.le _ (bothGiven_meas z (planarHistory q)).compl
  · refine Eq.mpr (congrArg (fun E => MeasurableSet[planarHistory t] E) ?_)
      (@MeasurableSet.empty Sample (planarHistory t))
    exact eq_empty_iff_forall_notMem.mpr fun _ he => h ⟨he.1,he.2.1⟩

theorem planar_first (z) :
    ∀ᵐ ω ∂law plane, planarTime z ω = decisionAt z ω ∧
      IsLeast {t : ℝ | 0 ≤ t ∧ centerForecast z t ω ∉ Ioo (0:ℝ) 1} (planarTime z ω).toReal := by
  filter_upwards [planarTime_eq z,centerForecast_path z,pending_endpoints z] with ω he hc hd
  have hh (t) (ht : 0 ≤ t) :
      centerForecast z t ω ∉ Ioo (0:ℝ) 1 ↔ (decisionAt z ω).toReal ≤ t := by
    rw [hc,← not_lt]
    exact not_congr (hd.2.2 t ht).2
  rw [he]
  exact ⟨rfl,⟨hd.1.le,(hh _ hd.1.le).mpr le_rfl⟩,fun _ h => (hh _ h.1).mp h.2⟩

theorem planar_common (t i w) :
    planarRecord t (world t i w) = planarRecord t w.1 := congrArg planeTrace (common_past t i w)

theorem planar_marginal (t i) {E : Set (Set Drop)}
    (he : MeasurableSet {ω | planeTrace (raw ω) ∈ E}) :
    coupled {w | planeTrace (raw (world t i w)) ∈ E} = law plane {ω | planeTrace (raw ω) ∈ E} :=
  marginal t i (E := planeTrace ⁻¹' E) he

end RsaFormal.ForceFront.DiskDecision
