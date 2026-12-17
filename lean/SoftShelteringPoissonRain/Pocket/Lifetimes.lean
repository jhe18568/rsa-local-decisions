import SoftShelteringPoissonRain.Pocket.Decision

/-! # Coverage and decision have distinct stopping events -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {z : Point} {X : Sky} {t : ℝ}

def tau (z : Point) (ω : Sample) := firstTime z (query z).I (raw ω)

def decisionAt (z : Point) (ω : Sample) := firstTime z (query z).Aᶜ (raw ω)

def promised (z : Point) (t : ℝ) := {ω | snapshot z t (raw ω) ∈ (query z).G}
def pending (z : Point) (t : ℝ) := {ω | snapshot z t (raw ω) ∈ (query z).A}

theorem tau_meas (z) : Measurable (tau z) := firstTime_meas _ (query z).I_meas

theorem decision_meas (z) : Measurable (decisionAt z) :=
  firstTime_meas z (E := (query z).Aᶜ) (query z).A_meas.compl

theorem promised_meas (z t) : MeasurableSet (promised z t) := snapshot_meas _ _ (query z).G_meas
theorem pending_meas (z t) : MeasurableSet (pending z t) := snapshot_meas _ _ (query z).A_meas

theorem hits_stay (h : RegularRain (arena z) plane X) : persists z (query z).I X :=
  fun _ _ _ h' ⟨p,hp,hc⟩ => ⟨p,seen_mono h h' hp,hc⟩

theorem width {S : Scene} (Z : Zone S) (Y : State) :
    Z.upper Y - Z.sure Y = Zone.event Z.A Y := by
  unfold Zone.upper Zone.sure
  linarith only [Z.sum_one Y]

theorem time_hit (h : RegularRain (arena z) plane X) (ht : 0 ≤ t) :
    ENNReal.ofReal t < firstTime z (query z).I X ↔
      ¬ ∃ p ∈ winnersAt (arena z) X, p.1 ∈ (query z).C ∧ p.2 ≤ t := by
  rw [firstTime_gt h (hits_stay h) ht]
  refine not_congr ?_
  change (∃ p ∈ through z t X, p ∈ (query z).C) ↔ _
  exact ⟨fun ⟨p,hp,hc⟩ => by
    obtain ⟨_,s,hs,hw⟩ := (through_mem h).mp hp
    exact ⟨_,hw,hc,hs⟩,fun ⟨p,hp,hc,hs⟩ =>
      ⟨p.1,(through_mem h).mpr ⟨(query z).sub hc,p.2,hs,hp⟩,hc⟩⟩

theorem tau_event (z) (ht : 0 ≤ t) :
    {ω | ENNReal.ofReal t < tau z ω} =ᵐ[law plane]
      {ω | snapshot z t (raw ω) ∉ (query z).I} := by
  filter_upwards [regular (arena z) plane_meas,through_ae z t] with ω h he
  exact propext ((firstTime_gt h (hits_stay h) ht).trans (by rw [he]))

theorem terminal_hit (h : RegularRain (arena z) plane X) (he : (query z).hit (seen (arena z) X)) :
    firstTime z (query z).I X ≠ ⊤ := by
  obtain ⟨p,hp,hc⟩ := ((query z).hit_seen h).mp he
  exact fun hh => (time_hit h (t := p.2) (le_of_lt (h.2.2 hp.1).2)).mp
    (hh.symm ▸ ENNReal.ofReal_lt_top) ⟨p,hp,hc,le_rfl⟩

theorem meeting_iff {S : Scene} (Z : Zone S) (Y : State) :
    Y ∈ Z.Aᶜ ↔ Z.upper Y = Z.sure Y := by
  rw [← sub_eq_zero,width]
  by_cases h : Y ∈ Z.A <;> simp [h,Zone.event]

theorem agreed {S : Scene} (Z : Zone S) (Y : State) : Z.sure Y ≤ Z.upper Y :=
  sub_nonneg.mp ((width Z Y).symm ▸ ((Zone.event_unit Z.A_meas).2 Y).1)

theorem decides (z : Point) :
    ∀ᵐ ω ∂law plane, persists z (query z).Aᶜ (raw ω) ∧ decisionAt z ω ≠ ⊤ ∧
      ∀ u : ℝ, 0 ≤ u → (ENNReal.ofReal u < decisionAt z ω ↔ through z u (raw ω) ∈ (query z).A) := by
  let Z := query z
  filter_upwards [Z.pathwise plane_meas (enclosing_query z),regular (arena z) plane_meas] with ω h hx
  have hp : persists z Z.Aᶜ (raw ω) := by
    intro s u hs hu hh
    rw [meeting_iff] at hh ⊢
    exact le_antisymm ((h.2.1 hs (hs.trans hu) hu).trans (hh.le.trans
      (h.1 hs (hs.trans hu) hu))) (agreed Z _)
  refine ⟨hp,?_,fun u hu => (firstTime_gt hx hp hu).trans not_not⟩
  obtain ⟨v,hv⟩ := ((eventually_ge_atTop (0:ℝ)).and h.2.2).exists
  have he : snapshot z v (raw ω) ∈ Z.Aᶜ := (meeting_iff _ _).mpr (hv.2.2.trans hv.2.1.symm)
  obtain ⟨q,hq⟩ := exists_rat_gt v
  have hq' : 0 ≤ q := by exact_mod_cast (hv.1.trans hq.le : 0 ≤ (q:ℝ))
  apply ne_of_lt
  exact lt_of_le_of_lt (iInf_le_of_le q (by rw [ite_eq_left ⟨hq',hp _ _ hv.1 hq.le he⟩]))
    ENNReal.ofReal_lt_top

theorem decision_event (z) (ht : 0 ≤ t) :
    {ω | ENNReal.ofReal t < decisionAt z ω} =ᵐ[law plane] pending z t := by
  filter_upwards [decides z,through_ae z t] with ω h he
  exact propext ((h.2.2 t ht).trans (by rw [he]; rfl))

end RsaFormal.ForceFront.Pocket
