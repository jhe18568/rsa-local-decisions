import SoftShelteringPoissonRain.DiskDecision.Shares

/-! # The older actual-hit-or-exhaustion clock on the same unbounded input -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


/-- The old clock waits even on a still open guaranteed hit. -/
def materialTime (z : Point) (ω : Sample) :=
  firstTime z ((query z).I ∪ (query z).L) (raw ω)

theorem material_meas (z) : Measurable (materialTime z) :=
  firstTime_meas _ ((query z).I_meas.union (query z).L_meas)

variable {z : Point} {X : Sky} {T : ℝ}

theorem spent_iff (z : Point) (Y : State) :
    Y ∈ (query z).I ∪ (query z).L ↔ (query z).v Y = 0 := by
  exact ⟨fun h => h.elim (query z).hit_closed And.right,
    fun hv => or_iff_not_imp_left.mpr (fun hn => ⟨hn,hv⟩)⟩

theorem spent_persists (h : RegularRain (arena z) plane X) :
    persists z ((query z).I ∪ (query z).L) X := by
  intro s t _ hst hs
  exact (spent_iff z _).mpr (le_bot_iff.mp
    (((query z).v_anti (seen_mono h hst)).trans_eq ((spent_iff z _).mp hs)))

theorem material_path {ω} (h : RegularRain (arena z) plane (raw ω)) (ht : 0 ≤ T) :
    ENNReal.ofReal T < materialTime z ω ↔ 0 < (query z).v (through z T (raw ω)) := by
  rw [materialTime,firstTime_gt h (spent_persists h) ht,spent_iff,pos_iff_ne_zero]

theorem material_event (z : Point) (ht : 0 ≤ T) :
    {ω | ENNReal.ofReal T < materialTime z ω} =ᵐ[law plane] liveAt z T := by
  filter_upwards [regular (arena z) plane_meas,through_ae z T] with ω hr he
  exact propext ((material_path hr ht).trans (by rw [he]; rfl))

theorem material_finite (z) :
    ∀ᵐ ω ∂law plane, materialTime z ω < ⊤ := by
  have hu := enclosing_query z
  filter_upwards [regular (arena z) plane_meas,cleared plane_meas hu.1
    (hu.2.mono subset_union_left) (query z).meas] with ω hr hh
  obtain ⟨t,ht,he⟩ := ((eventually_ge_atTop (0:ℝ)).and (stabilizes hr)).exists
  obtain ⟨v,hv,hc⟩ := right_constant hr t
  refine lt_of_le_of_lt (le_of_not_gt fun h => hh ?_) (ENNReal.ofReal_lt_top (r := t))
  have hx := (material_path hr ht).mp h
  have hy : through z t (raw ω) = seen (arena z) (raw ω) := by
    have hs : through z t (raw ω) ⊆ seen (arena z) (raw ω) :=
      fun _ h => (Finset.mem_filter.mp h).1
    refine Finset.Subset.antisymm hs ?_
    intro p hp
    rw [← hc v ⟨hv,le_rfl⟩]
    exact seen_mono hr hv.le (he.symm ▸ hp)
  rwa [hy] at hx

theorem material_order (z : Point) :
    ∀ᵐ ω ∂law plane, decisionAt z ω ≤ materialTime z ω ∧ materialTime z ω ≤ tau z ω ∧
      ∀ t : ℝ, 0 ≤ t →
        (decisionAt z ω ≤ ENNReal.ofReal t ∧ ENNReal.ofReal t < materialTime z ω ↔
          through z t (raw ω) ∈ (query z).G) := by
  filter_upwards [regular (arena z) plane_meas,decides z] with ω hr hd
  refine ⟨le_of_not_gt ?_,le_of_not_gt ?_,?_⟩
  · intro h
    obtain ⟨t,ht,h₁,h₂⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
    exact h₁.not_ge ((material_path hr ht).mpr ((hd.2.2 t ht).mp h₂).1).le
  · intro h
    obtain ⟨t,ht,h₁,h₂⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
    have hh : through z t (raw ω) ∈ (query z).I :=
      of_not_not (fun he => h₁.not_ge ((firstTime_gt hr (hits_stay hr) ht).mpr he).le)
    exact ((material_path hr ht).mp h₂).ne' ((query z).hit_closed hh)
  · intro t ht
    rw [← not_lt,hd.2.2 t ht,material_path hr ht]
    exact ⟨fun h => ⟨h.2,fun hf => h.1 ⟨h.2,hf⟩⟩,
      fun h => ⟨fun ha => h.2 ha.2,h.1⟩⟩

theorem guarantee_interval (z : Point) (ht : 0 ≤ T) :
    {ω | decisionAt z ω ≤ ENNReal.ofReal T ∧ ENNReal.ofReal T < materialTime z ω}
      =ᵐ[law plane] promised z T := by
  filter_upwards [material_order z,through_ae z T] with ω hr he
  exact propext ((hr.2.2 T ht).trans (by rw [he]; rfl))

theorem material_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z T, 1 ≤ T →
      (law plane).real {ω | ENNReal.ofReal T < materialTime z ω} =
        (law plane).real (liveAt z T) ∧
      (law plane).real (liveAt z T) ∈ Icc (c/√T) (C/√T) := by
  obtain ⟨c,C,hc,hC,h⟩ := current_bounds
  refine ⟨c,C,hc,hC,fun z T ht => ?_⟩
  obtain ⟨ha,hb,hd,hu⟩ := h z T ht
  exact ⟨measureReal_congr (material_event z (zero_le_one.trans ht)),ha.trans
    (hb.trans hd),hu⟩

end RsaFormal.ForceFront.DiskDecision
