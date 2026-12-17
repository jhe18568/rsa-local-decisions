import SoftShelteringPoissonRain.Pocket.Mixing

/-! # Two distinct infinite-mean waiting times for a prescribed point -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

open ProbabilityTheory

/-- The hitting clock belongs to the full unbounded, empty-start
process. The observation scene only supplies the material. -/
theorem hit_time_rule (z : Point) :
    ∀ᵐ ω ∂law plane, ∀ T : ℝ, 0 ≤ T →
      (ENNReal.ofReal T < tau z ω ↔
        ¬ ∃ p ∈ winnersAt (arena z) (raw ω), euclid p.1.2 z < 1/2 ∧ p.2 ≤ T) := by
  filter_upwards [regular (arena z) plane_meas] with ω h
  intro T hT
  rw [tau,time_hit h hT,target_set]
  exact not_congr (exists_congr fun p => and_congr_right fun hp =>
    and_congr (and_iff_right (h.2.2 hp.1).1) Iff.rfl)

/-- The right-continuous decision time is the first instant the bounds
meet. The strict-past definition uses countably many rational times. -/
theorem decision_rule (z : Point) :
    ∀ᵐ ω ∂law plane, decisionAt z ω ≠ ⊤ ∧ ∀ T : ℝ, 0 ≤ T →
      (decisionAt z ω ≤ ENNReal.ofReal T ↔
        (query z).sure (through z T (raw ω)) = (query z).upper (through z T (raw ω))) := by
  filter_upwards [decides z] with ω h
  refine ⟨h.2.1,fun T ht => ?_⟩
  rw [← not_lt,h.2.2 T ht,eq_comm]
  exact meeting_iff _ _

theorem decision_tail (z : Point) {T} (ht : 0 ≤ T) :
    law plane {ω | ENNReal.ofReal T < decisionAt z ω} = law plane (pending z T) :=
  measure_congr (decision_event z ht)

/-- Both constants work for every prescribed z. No single exceptional
set over an uncountable family of observation points is required. -/
theorem six_disk_wait {t₀ : ℝ} (ht : 0 < t₀) :
    ∃ cG cA : ℝ, 0 < cG ∧ 0 < cA ∧ ∀ z : Point,
    (0 < law plane (promised z t₀)) ∧
    (∀ T : ℝ, max 1 t₀ ≤ T →
      cG / √T ≤ (law plane).real (joint z t₀ T) ∧
      (law plane).real {ω | ENNReal.ofReal T < decisionAt z ω} =
        (law plane).real (pending z T) ∧
      cA / T ≤ (law plane).real (pending z T)) ∧
    (∀ T : ℝ, t₀ < T → ∀ W : Set Point, 0 < volume.real W →
      (law plane).real (joint z t₀ T) ≤ (law plane).real (promised z T) ∧
      (law plane).real (promised z T) ≤
        areaMean (arena z) (law plane) W - areaMean (arena z) (old plane T) W) ∧
    (∀ᵐ ω ∂given z t₀, tau z ω < ⊤ ∧ remaining z t₀ ω < ⊤) ∧
    (∫⁻ ω, remaining z t₀ ω ∂given z t₀) = ⊤ ∧
    (∀ᵐ ω ∂law plane, decisionAt z ω ≠ ⊤) ∧ (∫⁻ ω, decisionAt z ω ∂law plane) = ⊤ := by
  refine ⟨constant t₀ false,constant t₀ true,constant_pos ht _,constant_pos ht _,fun z =>
    ⟨promise_pos z ht,?_,fun T hT W hw => known_part z ht.le (ht.trans hT) hT.le hw,
      remaining_finite z ht,conditional_diverges z ht,(decides z).mono fun _ h => h.2.1,
      decision_diverges z⟩⟩
  intro T hT
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hT
  exact ⟨guaranteed_tail z ht h₂ h₁,measureReal_congr (decision_event z (ht.le.trans h₂)),
    pending_tail z ht h₂ h₁⟩

/-- The first assertion of Corollary wait. The average is taken under
the normalized law on G, where the decision has already been made. -/
theorem guaranteed_wait {t₀ : ℝ} (ht : 0 < t₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : Point,
      0 < law plane (promised z t₀) ∧
      (∀ T : ℝ, max 1 t₀ ≤ T → c / √T ≤ (law plane).real (joint z t₀ T)) ∧
      (∀ T : ℝ, t₀ < T → ∀ W : Set Point, 0 < volume.real W →
        (law plane).real (joint z t₀ T) ≤ (law plane).real (promised z T) ∧
        (law plane).real (promised z T) ≤
          areaMean (arena z) (law plane) W - areaMean (arena z) (old plane T) W) ∧
      (∀ᵐ ω ∂given z t₀, decisionAt z ω ≤ ENNReal.ofReal t₀ ∧
        ENNReal.ofReal t₀ < tau z ω ∧ tau z ω < ⊤ ∧ remaining z t₀ ω < ⊤) ∧
      (∫⁻ ω, remaining z t₀ ω ∂given z t₀) = ⊤ := by
  refine ⟨constant t₀ false,constant_pos ht false,fun z => ⟨promise_pos z ht,
    fun T hT => guaranteed_tail z ht (le_of_max_le_right hT) (le_of_max_le_left hT),
    fun T hT W hw => known_part z ht.le (ht.trans hT) hT.le hw,?_,conditional_diverges z ht⟩⟩
  filter_upwards [decision_on_promise z ht,remaining_finite z ht] with ω hD hτ
  exact ⟨hD.1,hD.2,hτ⟩

/-- The second assertion, unconditioned. We take the auxiliary
construction time to be 1. The crossing band gives one constant
valid for all prescribed points and all real T at least 1. -/
theorem decision_time :
    ∃ c : ℝ, 0 < c ∧ ∀ z : Point,
      Measurable (decisionAt z) ∧ IsStoppingTime rainFiltration.rightCont (decisionAt z) ∧
      (∀ T : ℝ, 0 ≤ T →
        law plane {ω | ENNReal.ofReal T < decisionAt z ω} = law plane (pending z T) ∧
        law plane (pending z T) = law plane (bothGiven z (rainHistory T))) ∧
      (∀ T : ℝ, 1 ≤ T → c / T ≤ (law plane).real (pending z T)) ∧
      (∀ᵐ ω ∂law plane, decisionAt z ω < ⊤ ∧
        IsLeast (entryTimes z ω) (decisionAt z ω).toReal ∧
        ∀ T : ℝ, 0 ≤ T → (ω ∈ uncertain z T ↔ T < (decisionAt z ω).toReal)) ∧
      (∫⁻ ω, decisionAt z ω ∂law plane) = ⊤ := by
  refine ⟨bandConstant 1,bandConstant_pos zero_lt_one,fun z =>
    ⟨decision_meas z,decision_stopping z,fun T hT =>
      ⟨decision_tail z hT,measure_congr (both_given_history z hT).1.symm⟩,?_,?_,
      crossing_diverges z⟩⟩
  · intro T hT
    obtain ⟨h₁,h₂⟩ := balanced_tail z zero_lt_one hT hT
    exact (h₁.trans h₂).trans_eq (measureReal_congr
      (both_given_history z (zero_le_one.trans hT)).1)
  · filter_upwards [pending_endpoints z,first_entry z] with ω h he
    exact ⟨h.2.1,he.2.1,fun T hT => (h.2.2 T hT).2⟩

/-- At a deterministic time G means the point is still bare and its
terminal hit has conditional probability one. -/
theorem promised_conditional (z : Point) {t : ℝ} (ht : 0 ≤ t) :
    promised z t =ᵐ[law plane] {ω | ENNReal.ofReal t < tau z ω ∧
      probabilityGiven (rainHistory t) (finalHit z) ω = 1} := by
  obtain ⟨h₁,h₂,_⟩ := information_order z t
  have hh := (forecast_law z ht (h₁.trans h₂) le_rfl).1
  filter_upwards [hh,regular (arena z) plane_meas,through_ae z t,tau_event z ht] with ω he hr hc hτ
  have hg := (classify_forecast hr ht).1
  rw [hc] at hg
  apply propext
  rw [← he,hg,mem_union]
  exact ⟨fun h => ⟨(iff_of_eq hτ).mpr (fun hi => h.1.ne' ((query z).hit_closed hi)),.inr h⟩,
    fun h => h.2.resolve_left ((iff_of_eq hτ).mp h.1)⟩

theorem given_probability (z : Point) {t : ℝ} (ht : 0 < t) :
    IsProbabilityMeasure (given z t) ∧ given z t (promised z t) = 1 :=
  ⟨cond_isProbabilityMeasure (promise_pos z ht).ne',
    cond_apply_self (promise_pos z ht).ne' (measure_ne_top _ _)⟩

/-- The lower and upper guarantees are monotone with the jump
included, on the same trajectories and for every pair of times. -/
theorem inclusive_guarantees (z : Point) :
    ∀ᵐ ω ∂law plane,
      MonotoneOn (fun t => (query z).sure (through z t (raw ω))) (Ici 0) ∧
      AntitoneOn (fun t => (query z).upper (through z t (raw ω))) (Ici 0) := by
  filter_upwards [regular (arena z) plane_meas,(query z).pathwise plane_meas (enclosing_query z)]
    with ω hr hp
  have step (f : State → ℝ)
      (h : MonotoneOn (fun t => f (snapshot z t (raw ω))) (Ici 0)) :
      MonotoneOn (fun t => f (through z t (raw ω))) (Ici 0) := by
    intro s hs t _ hst
    obtain ⟨v,hv,h₁⟩ := right_constant hr s
    obtain ⟨u,hu,h₂⟩ := right_constant hr t
    have hm := lt_min hv (hst.trans_lt hu)
    have h₀ : 0 ≤ s := hs
    dsimp only
    rw [← h₁ (min v u) ⟨hm,min_le_left _ _⟩,← h₂ u ⟨hu,le_rfl⟩]
    exact h (h₀.trans hm.le) ((h₀.trans hst).trans hu.le) (min_le_right _ _)
  have hh := step (fun Y => -(query z).upper Y)
    (fun _ hs _ ht hst => neg_le_neg (hp.2.1 hs ht hst))
  exact ⟨step _ hp.1,fun _ hs _ ht hst => neg_le_neg_iff.mp (hh hs ht hst)⟩

end RsaFormal.ForceFront.Pocket
