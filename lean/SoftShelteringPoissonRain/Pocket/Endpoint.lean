import SoftShelteringPoissonRain.Pocket.Conditioning

/-! # Strict and inclusive indecision intervals on one common set of paths -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {z : Point} {t : ℝ} {X : Sky}

theorem no_initial_marks (h : RegularRain (arena z) plane X) :
    snapshot z 0 X = ∅ ∧ through z 0 X = ∅ := by
  constructor
  · ext p
    simp only [snapshot,before_mem h,Finset.notMem_empty,iff_false]
    exact fun ⟨_,_,hp,ht⟩ => ht.not_ge (le_of_lt (h.2.2 hp.1).2)
  · ext p
    simp only [through_mem h,Finset.notMem_empty,iff_false]
    exact fun ⟨_,_,ht,hp⟩ => ht.not_gt (h.2.2 hp.1).2

/-- A positive crossing mass at time one rules out an initially
determined outcome by persistence of the certificates. -/
theorem initial_pending (z : Point) : ∅ ∈ (query z).A := by
  by_contra hn
  have hp : 0 < (law plane).real (pending z 1) :=
    (div_pos (constant_pos zero_lt_one true) zero_lt_one).trans_le
      (pending_tail z zero_lt_one le_rfl le_rfl)
  apply hp.ne'
  rw [measureReal_eq_zero_iff,measure_eq_zero_iff_ae_notMem]
  filter_upwards [regular (arena z) plane_meas,decides z] with ω h hd
  exact hd.1 0 1 le_rfl zero_le_one (by rw [(no_initial_marks h).1]; exact hn)

theorem match_through (h : RegularRain (arena z) plane X) (ht : 0 < t) :
    ∃ s ∈ Ioo 0 t, through z s X = snapshot z t X := by
  obtain ⟨s,hs,hs',he⟩ := match_left h ht
  refine ⟨s,⟨hs,hs'⟩,Finset.Subset.antisymm ?_ ?_⟩
  · intro p hp
    obtain ⟨hp,u,hu,hq⟩ := (through_mem h).mp hp
    exact (before_mem h).mpr ⟨hp,u,hq,hu.trans_lt hs'⟩
  · rw [snapshot,← he]
    intro p hp
    obtain ⟨hp,u,hq,hu⟩ := (before_mem h).mp hp
    exact (through_mem h).mpr ⟨hp,u,hu.le,hq⟩

theorem pending_endpoints (z : Point) :
    ∀ᵐ ω ∂law plane, 0 < (decisionAt z ω).toReal ∧ decisionAt z ω < ⊤ ∧
      ∀ t : ℝ, 0 ≤ t →
        (ω ∈ pending z t ↔ t ≤ (decisionAt z ω).toReal) ∧
        (ω ∈ uncertain z t ↔ t < (decisionAt z ω).toReal) := by
  filter_upwards [regular (arena z) plane_meas,decides z] with ω h hd
  have H (u : ℝ) (hu : 0 ≤ u) :
      through z u (raw ω) ∈ (query z).A ↔ u < (decisionAt z ω).toReal :=
    (hd.2.2 u hu).symm.trans (ENNReal.ofReal_lt_iff_lt_toReal hu hd.2.1)
  have h₀ : 0 < (decisionAt z ω).toReal :=
    (H 0 le_rfl).mp (by rw [(no_initial_marks h).2]; exact initial_pending z)
  refine ⟨h₀,hd.2.1.lt_top,fun t ht =>
    ⟨?_,(classify_forecast h ht).2.2.trans (H _ ht)⟩⟩
  constructor
  · intro ha
    by_contra! he
    have hl := (ENNReal.lt_ofReal_iff_toReal_lt hd.2.1).mpr he
    rw [decisionAt,firstTime,iInf_lt_iff] at hl
    obtain ⟨q,hq⟩ := hl
    split at hq
    · rename_i hq'
      have hq₀ : 0 ≤ (q:ℝ) := by exact_mod_cast hq'.1
      exact hd.1 q t hq₀ (ENNReal.ofReal_lt_ofReal_iff'.mp hq).1.le hq'.2 ha
    · exact (not_top_lt hq).elim
  · intro hle
    change snapshot z t (raw ω) ∈ (query z).A
    rcases ht.eq_or_lt with rfl|ht
    · rw [(no_initial_marks h).1]
      exact initial_pending z
    obtain ⟨s,hs,he⟩ := match_through h ht
    rw [← he]
    exact (H s hs.1.le).mpr (hs.2.trans_le hle)

theorem pending_antitone (z : Point) :
    ∀ᵐ ω ∂law plane, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      (ω ∈ pending z t → ω ∈ pending z s) ∧
      (ω ∈ uncertain z t → ω ∈ uncertain z s) ∧
      (s < t → ω ∈ pending z t → ω ∈ uncertain z s) := by
  filter_upwards [pending_endpoints z] with ω h
  intro s t hs hst
  obtain ⟨hs₁,hs₂⟩ := h.2.2 s hs
  obtain ⟨ht₁,ht₂⟩ := h.2.2 t (hs.trans hst)
  exact ⟨fun ht => hs₁.mpr (hst.trans (ht₁.mp ht)),
    fun ht => hs₂.mpr (hst.trans_lt (ht₂.mp ht)),
    fun hst ht => hs₂.mpr (hst.trans_le (ht₁.mp ht))⟩

end RsaFormal.ForceFront.Pocket
