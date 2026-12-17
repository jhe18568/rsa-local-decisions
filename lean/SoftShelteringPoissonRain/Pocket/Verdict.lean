import SoftShelteringPoissonRain.Pocket.Meeting

/-! # The first decision agrees with the terminal outcome and cannot be reversed -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {t : ℝ}

theorem inclusive_truth (z : Point) :
    ∀ᵐ ω ∂law plane, ∀ t : ℝ, 0 ≤ t →
      (query z).sure (through z t (raw ω)) ≤ (finalHit z).indicator (1 : Sample → ℝ) ω ∧
      (finalHit z).indicator (1 : Sample → ℝ) ω ≤ (query z).upper (through z t (raw ω)) := by
  let Z := query z
  filter_upwards [regular (arena z) plane_meas,Z.pathwise plane_meas (enclosing_query z)]
    with ω hr hp
  intro t ht
  obtain ⟨v,hv,he⟩ := right_constant hr t
  obtain ⟨u,hu,h₁,h₂⟩ := ((eventually_ge_atTop v).and hp.2.2).exists
  have hv' := ht.trans hv.le
  have h₃ := (hp.1 hv' (hv'.trans hu) hu).trans_eq h₁
  have h₄ := h₂.symm.trans_le (hp.2.1 hv' (hv'.trans hu) hu)
  have hm : ω ∈ finalHit z ↔ seen (arena z) (raw ω) ∈ Z.I :=
    (finalHit_iff hr).trans (Z.hit_seen hr).symm
  have hi : (finalHit z).indicator (1 : Sample → ℝ) ω =
      Zone.event Z.I (seen (arena z) (raw ω)) := by
    simp only [indicator,Zone.event,hm,Pi.one_apply]
  rw [hi,← he v ⟨hv,le_rfl⟩]
  exact ⟨h₃,h₄⟩

theorem correct_from_decision (z : Point) :
    ∀ᵐ ω ∂law plane, ∀ t : ℝ, (decisionAt z ω).toReal ≤ t →
      forecast z t ω = (finalHit z).indicator (1 : Sample → ℝ) ω := by
  filter_upwards [inclusive_truth z,first_entry z,regular (arena z) plane_meas] with ω hp he hr
  intro t ht
  have ht' : t ∈ entryTimes z ω := he.1.symm ▸ (show t ∈ Ici _ from ht)
  have ha := (resolved_iff z _).mp ht'.2
  have hh := (meeting_iff (query z) _).mp ha
  obtain ⟨h₁,h₂⟩ := hp t ht'.1
  have he' := le_antisymm h₁ (h₂.trans_eq hh)
  rw [← he',(query z).sure_eq]
  rcases ht'.2 with hi|hl
  · rw [Zone.event,indicator_of_mem hi]
    exact (classify_forecast hr ht'.1).1.mpr hi
  · have hi : through z t (raw ω) ∉ (query z).I ∪ (query z).G :=
      fun h => h.elim hl.1 fun hg => hg.1.ne' hl.2
    rw [Zone.event,indicator_of_notMem hi]
    exact (classify_forecast hr ht'.1).2.1.mpr hl

theorem decision_on_promise (z : Point) (ht : 0 < t) :
    ∀ᵐ ω ∂given z t, decisionAt z ω ≤ ENNReal.ofReal t ∧ ENNReal.ofReal t < tau z ω := by
  have ha : given z t ≪ law plane := ProbabilityTheory.cond_absolutelyContinuous
  have hp : ∀ᵐ ω ∂given z t, ω ∈ promised z t :=
    ProbabilityTheory.ae_cond_of_forall_mem (promised_meas z t) fun _ h => h
  filter_upwards [hp,ha.ae_le (decides z),ha.ae_le (through_ae z t),
    ha.ae_le (tau_event z ht.le)] with ω h hd h' hτ
  refine ⟨le_of_not_gt fun hh => ?_,(iff_of_eq hτ).mpr ?_⟩
  · have hu := (hd.2.2 t ht.le).mp hh
    rw [h'] at hu
    exact h.2 hu.2
  · exact fun hi => h.1.ne' ((query z).hit_closed hi)

end RsaFormal.ForceFront.Pocket
