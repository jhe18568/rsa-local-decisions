import SoftShelteringPoissonRain.Pocket.Endpoint

/-! # First entry, the deciding local mark and absence of deterministic atoms -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {z : Point} {t : ℝ}

def resolved (z : Point) := (query z).I ∪ (query z).G ∪ (query z).L

theorem resolved_iff (z : Point) (Y : State) : Y ∈ resolved z ↔ Y ∉ (query z).A := by
  let Z := query z
  change (Z.hit Y ∨ 0 < Z.v Y ∧ ¬ Z.threat Y) ∨ ¬ Z.hit Y ∧ Z.v Y = 0 ↔
    ¬ (0 < Z.v Y ∧ Z.threat Y)
  by_cases h : Z.hit Y
  · simp [h,Z.hit_closed h]
  · rcases (show 0 ≤ Z.v Y from bot_le).eq_or_lt with he|he
    · simp [he.symm,h]
    · simp [he,he.ne',h]

def entryTimes (z : Point) (ω : Sample) :=
  {t : ℝ | 0 ≤ t ∧ through z t (raw ω) ∈ resolved z}

theorem first_entry (z : Point) :
    ∀ᵐ ω ∂law plane, entryTimes z ω = Ici (decisionAt z ω).toReal ∧
      IsLeast (entryTimes z ω) (decisionAt z ω).toReal ∧
      sInf (entryTimes z ω) = (decisionAt z ω).toReal := by
  filter_upwards [pending_endpoints z,regular (arena z) plane_meas] with ω h hr
  have he : entryTimes z ω = Ici (decisionAt z ω).toReal := by
    ext t
    rw [entryTimes,mem_ofPred_eq,mem_Ici,resolved_iff]
    by_cases ht : 0 ≤ t
    · rw [← (classify_forecast hr ht).2.2,(h.2.2 _ ht).2,not_lt,and_iff_right ht]
    · exact iff_of_false (fun hh => ht hh.1) (fun hh => ht (h.1.le.trans hh))
  rw [he]
  exact ⟨rfl,isLeast_Ici,isLeast_Ici.csInf_eq⟩

theorem decision_mark (z : Point) :
    ∀ᵐ ω ∂law plane, ∃! p : Atom,
      p ∈ winnersAt (arena z) (raw ω) ∧ p.1 ∈ (query z).W ∧ p.2 = (decisionAt z ω).toReal := by
  filter_upwards [pending_endpoints z,regular (arena z) plane_meas] with ω h hr
  let u := (decisionAt z ω).toReal
  have hu : 0 ≤ u := h.1.le
  have h₁ : snapshot z u (raw ω) ∈ (query z).A := (h.2.2 u hu).1.mpr le_rfl
  have h₂ : through z u (raw ω) ∉ (query z).A := fun ha =>
    lt_irrefl u ((h.2.2 u hu).2.mp ((classify_forecast hr hu).2.2.mpr ha))
  suffices hb : ∃ p ∈ winnersAt (arena z) (raw ω), p.1 ∈ (query z).W ∧ p.2 = u by
    obtain ⟨p,hp,hc,ht⟩ := hb
    exact ⟨p,⟨hp,hc,ht⟩,fun q hq => hr.2.1 hq.1.1 hp.1 (hq.2.2.trans ht.symm)⟩
  by_contra hn
  have he (p) (hp : p ∈ (query z).W) :
      p ∈ snapshot z u (raw ω) ↔ p ∈ through z u (raw ω) := by
    rw [snapshot,before_mem hr,through_mem hr]
    exact and_congr_right fun _ =>
      ⟨fun ⟨s,hs,hs'⟩ => ⟨s,hs'.le,hs⟩,fun ⟨s,hs,hs'⟩ =>
        ⟨s,hs',hs.lt_of_ne fun h => hn ⟨(p,s),hs',hp,h⟩⟩⟩
  exact h₂ (((query z).classes_local (fun _ h => ((before_mem hr).mp h).1)
    (fun _ h => ((through_mem hr).mp h).1) he).2.2.2.mp h₁)

theorem decision_atomless (z : Point) (t : ℝ) :
    law plane {ω | (decisionAt z ω).toReal = t} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [decision_mark z,Saturation.cutoff plane t] with ω hm hc
  obtain ⟨p,⟨hp,_,ht⟩,_⟩ := hm
  intro he
  have he' : p.2 = t := ht.trans he
  exact he'.not_lt (hc.symm.subset ⟨hp.1,he'.le⟩).2

theorem double_time (z : Point) (ht : 0 < t) :
    pending z (2*t) ≤ᵐ[law plane] {ω | ENNReal.ofReal t < decisionAt z ω} := by
  filter_upwards [pending_endpoints z] with ω h
  intro hp
  exact (ENNReal.ofReal_lt_iff_lt_toReal ht.le h.2.1.ne).mpr
    ((show t < 2*t by linarith).trans_le ((h.2.2 _ (by positivity : 0 ≤ 2*t)).1.mp hp))

end RsaFormal.ForceFront.Pocket
