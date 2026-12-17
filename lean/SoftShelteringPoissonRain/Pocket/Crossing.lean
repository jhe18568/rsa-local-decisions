import SoftShelteringPoissonRain.Pocket.Observable

/-! # Uniform conditional probabilities throughout the wait in a crossing hole -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {z : Point} {t : ℝ} {a : Box} {ω : Sample}

/-- Persistent lower bounds in the *same* pocket even if there
have been arbitrarily many proposals elsewhere since its formation. -/
theorem crossing_bounds (h : Fits z a) (hd : crosses z a)
    (hr : RegularRain (arena z) plane (raw ω)) (ht : 0 ≤ t)
    (hi : present a (through z t (raw ω))) (hu : ω ∈ uncertain z t) :
    freeNear z (through z t (raw ω)) = hole a ∧
    forecast z t ω = poseMeasure.real (hole a ∩ (query z).C) / size a ∧
    forecast z t ω ∈ Icc (1/576:ℝ) (1-1/576) ∧
    ENNReal.ofReal (π*gap a^2/16) ≤ (query z).v (through z t (raw ω)) ∧
    ENNReal.ofReal (π*gap a^2/16) ≤ (query z).J (through z t (raw ω)) 1 := by
  let x := arrivals t ω
  have he : raw x = raw ω ∩ byTime t := raw_cut _ _
  have hrx := hr.sub (he.subset.trans inter_subset_left)
  have hse : seen (arena z) (raw x) = through z t (raw ω) := by rw [he,seen_inclusive hr]
  have hx : raw x ⊆ earlier (t+1) :=
    fun p hp => (show p.2 ≤ t from (he.subset hp).2).trans_lt (lt_add_one t)
  have ha := (classify_forecast hr ht).2.2.mp hu
  have hw : waiting a (through z t (raw ω)) :=
    by_contra fun hn => ha.1.ne' (full h hi hn)
  rw [← hse] at hi hw ⊢
  have hn : ¬ struck (arena z) (query z).C (raw x) :=
    fun hs => no_old_hit h (seen_legal hrx) hi hw (((query z).hit_seen hrx).mpr hs)
  have ht' : 0 ≤ t+1 := by linarith
  have hf : forecast z t ω = (query z).chance plane (t+1) (positions (arena z) (raw x)) := by
    change replayChance z (raw x) = _
    rw [replayChance,ite_eq_right hn,restart_clock z ht']
  obtain ⟨_,_,hp,hq⟩ := patches h.1 hd
  rw [hf]
  exact ⟨recover_hole h (seen_legal hrx) hi hw,chance_eq h ht' hrx hx hi hw,
    both_possible h hd ht' hrx hx hi hw,subdisk h (seen_legal hrx) hi hw hp hq⟩

theorem crossing_forecast (z : Point) (ht : 0 < t) :
    ∀ᵐ ω ∂law plane, ω ∈ protection z true t →
      t < (decisionAt z ω).toReal ∧
      ∃ a, Fits z a ∧ crosses z a ∧ openingRate z t ω = size a ∧
        ∀ u ∈ Ico t (decisionAt z ω).toReal,
          freeNear z (through z u (raw ω)) = hole a ∧
          forecast z u ω = poseMeasure.real (hole a ∩ (query z).C) / size a ∧
          forecast z u ω ∈ Icc (1/576:ℝ) (1-1/576) ∧
          ENNReal.ofReal (π*gap a^2/16) ≤ (query z).v (through z u (raw ω)) ∧
          ENNReal.ofReal (π*gap a^2/16) ≤ (query z).J (through z u (raw ω)) 1 := by
  filter_upwards [regular (arena z) plane_meas,pending_endpoints z,through_ae z t] with ω hr hd he
  intro hh
  let x := cut (earlier t) ω
  have h₁ : raw x = past t (raw ω) := raw_cut _ _
  have hrx := hr.sub (h₁.subset.trans inter_subset_left)
  obtain ⟨a,ha,hc,hi,hw,hv⟩ := openRate_eq (x := x) (cross := true) hh hrx
    (h₁.subset.trans inter_subset_right)
  have ha' : through z t (raw ω) ∈ (query z).A := by
    rw [he,snapshot,← h₁]
    exact undecided ha hc (seen_legal hrx) hi hw
  refine ⟨(hd.2.2 t ht.le).2.mp ((classify_forecast hr ht.le).2.2.mpr ha'),
    a,ha,hc,hv,?_⟩
  intro u hu
  have hu' := ht.le.trans hu.1
  apply crossing_bounds ha hc hr hu' _ ((hd.2.2 _ hu').2.mpr hu.2)
  apply hi.mono
  rw [h₁]
  intro p hp
  obtain ⟨hp,s,hs,hs'⟩ := (before_mem hr).mp hp
  exact (through_mem hr).mpr ⟨hp,s,hs'.le.trans hu.1,hs⟩

end RsaFormal.ForceFront.Pocket
