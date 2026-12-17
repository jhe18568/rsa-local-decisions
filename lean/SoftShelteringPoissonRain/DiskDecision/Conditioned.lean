import SoftShelteringPoissonRain.DiskDecision.Separation

/-! # Conditioning on future coverage and on a fixed early promise -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


open ProbabilityTheory
local notation "P" => Measure.real (law plane)
variable {t T : ℝ}

def waitingHit (z : Point) (T : ℝ) := {ω | ENNReal.ofReal T < tau z ω ∧ tau z ω < ⊤}

theorem waitingHit_meas (z T) : MeasurableSet (waitingHit z T) :=
  (measurableSet_lt measurable_const (tau_meas z)).inter (finalHit_meas z)

/-- Exactly the deficit event, including only paths with a finite hit. -/
theorem waiting_mass (z) (ht : 0 ≤ T) : P (waitingHit z T) = deficit z T := by
  have he : finalHit z =ᵐ[law plane] covered z T ∪ waitingHit z T := by
    filter_upwards [tau_event z ht] with ω h
    have hh : ω ∈ covered z T ↔ tau z ω ≤ ENNReal.ofReal T := by
      rw [← not_lt]
      exact (not_not.symm.trans (not_congr (iff_of_eq h).symm))
    apply propext
    change tau z ω < ⊤ ↔ ω ∈ covered z T ∨ ENNReal.ofReal T < tau z ω ∧ tau z ω < ⊤
    rw [hh]
    exact ⟨fun f => (le_or_gt _ _).imp id (fun h' => ⟨h',f⟩),
      fun h' => h'.elim (fun h'' => h''.trans_lt ENNReal.ofReal_lt_top) And.right⟩
  have hd : AEDisjoint (law plane) (covered z T) (waitingHit z T) := by
    have hd' : ∀ᵐ ω ∂law plane, ω ∉ covered z T ∩ waitingHit z T := by
      filter_upwards [tau_event z ht] with ω h
      exact fun ⟨ha,hb⟩ => (show ω ∉ covered z T from h ▸ hb.1) ha
    simpa only [AEDisjoint,not_not,Set.ofPred_mem_eq] using ae_iff.mp hd'
  rw [deficit,covered_mass,Zone.terminal_probability _ plane_meas,
    ← measureReal_congr (show finalHit z =ᵐ[law plane] {ω | struck (arena z) (query z).C (raw ω)}
      from (regular (arena z) plane_meas).mono fun _ h => propext (finalHit_iff h)),
    measureReal_congr he,measureReal_union₀ (waitingHit_meas _ _).nullMeasurableSet hd,
    add_sub_cancel_left]

theorem promised_waiting (z) (ht : 0 ≤ T) :
    promised z T ≤ᵐ[law plane] waitingHit z T := by
  filter_upwards [finite_on_promise z ht,guarantee_interval z ht,material_order z]
    with ω hf hg ho
  intro h
  exact ⟨(show ENNReal.ofReal T < materialTime z ω from (hg.symm ▸ h).2).trans_le ho.2.1,
    (hf h).lt_top⟩

theorem conditional_fraction (z) (ht : 0 ≤ T) {A : Set Sample}
    (ha : A ≤ᵐ[law plane] waitingHit z T) :
    (cond (law plane) (waitingHit z T)).real A = P A / deficit z T := by
  have he : waitingHit z T ∩ A =ᵐ[law plane] A := by
    filter_upwards [ha] with ω h
    exact propext (and_iff_right_of_imp h)
  rw [measureReal_def,cond_apply (waitingHit_meas z T),measure_congr he,
    ENNReal.toReal_mul,ENNReal.toReal_inv,mul_comm,← div_eq_mul_inv,
    ← waiting_mass z ht]
  rfl

theorem waiting_probability (z) (hT : 0 ≤ T) :
    IsProbabilityMeasure (cond (law plane) (waitingHit z T)) := by
  have ht : 0 < T+1 := by linarith
  apply cond_isProbabilityMeasure
  refine ((promise_pos z ht).trans_le (measure_mono_ae ?_)).ne'
  filter_upwards [promised_waiting z ht.le] with ω h
  intro h'
  exact ⟨(ENNReal.ofReal_le_ofReal (show T ≤ T+1 by linarith)).trans_lt (h h').1,(h h').2⟩

theorem promised_given_waiting (z) (ht : 0 ≤ T) :
    (cond (law plane) (waitingHit z T)).real (promised z T) = P (promised z T) / deficit z T :=
  conditional_fraction z ht (promised_waiting z ht)

theorem early_given_waiting (z) (ht : 0 ≤ t) (hT : t ≤ T) :
    (cond (law plane) (waitingHit z T)).real (promised z t) = P (joint z t T) / deficit z T := by
  have hh := ht.trans hT
  have he : waitingHit z T ∩ promised z t =ᵐ[law plane] joint z t T := by
    filter_upwards [finite_on_promise z ht] with ω h
    exact propext ⟨fun a => ⟨a.2,a.1.1⟩,fun a => ⟨⟨a.2,(h a.1).lt_top⟩,a.1⟩⟩
  rw [measureReal_def,cond_apply (waitingHit_meas z T),measure_congr he,
    ENNReal.toReal_mul,ENNReal.toReal_inv,mul_comm,← div_eq_mul_inv,← waiting_mass z hh]
  rfl

/-- The time argument here is the excess over the cut, not absolute time. -/
theorem conditional_remaining (z) (ht : 0 < t) (hT : 0 ≤ T) :
    (given z t).real {ω | T < (remaining z t ω).toReal} = P (joint z t (T+t)) / P (promised z t) := by
  have he : promised z t ∩ {ω | T < (remaining z t ω).toReal} =ᵐ[law plane] joint z t (T+t) := by
    filter_upwards [finite_on_promise z ht.le] with ω h
    apply propext
    refine and_congr_right fun h₁ => ?_
    rw [mem_ofPred_eq,mem_ofPred_eq,← ENNReal.ofReal_lt_iff_lt_toReal (b := remaining z t ω) hT
      ((lt_of_le_of_lt (tsub_le_self : remaining z t ω ≤ tau z ω) (h h₁).lt_top).ne),
      remaining,lt_tsub_iff_right,← ENNReal.ofReal_add hT ht.le]
  rw [measureReal_def,given,cond_apply (promised_meas z t),measure_congr he,
    ENNReal.toReal_mul,ENNReal.toReal_inv,mul_comm,← div_eq_mul_inv]
  rfl

theorem remaining_bounds (ht : 0 < t) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z T, 1 ≤ T →
      (given z t).real {ω | T < (remaining z t ω).toReal} ∈ Icc (c / √T) (C / √T) := by
  obtain ⟨C,hC,h⟩ := wait_bounds
  obtain ⟨b,hb,g⟩ := h t ht
  let d := b / √(max 1 t)
  have hd : 0 < d := div_pos hb (sqrt_pos.mpr (lt_max_of_lt_right ht))
  have h₁ := div_pos (Pocket.constant_pos ht false) (show 0 < √(1+t) by positivity)
  refine ⟨_,C / d,h₁,div_pos hC hd,fun z T hT => ?_⟩
  have hT' := zero_lt_one.trans_le hT
  constructor
  · have := (given_probability z ht).1
    have hlow := ENNReal.toReal_mono (measure_ne_top _ _) (conditional_tail z ht hT)
    rw [ENNReal.toReal_ofReal (div_pos h₁ (sqrt_pos.mpr hT')).le] at hlow
    exact hlow
  · have he : d ≤ P (promised z t) := (g z _ le_rfl).1.trans (measureReal_mono inter_subset_left)
    obtain ⟨_,a,e,f,u⟩ := g z (T+t) (max_le (by linarith) (by linarith))
    have hu := (a.trans (e.trans (f.trans u))).trans
      (div_le_div_of_nonneg_left hC.le (sqrt_pos.mpr hT') (sqrt_le_sqrt (by linarith : T ≤ T+t)))
    rw [conditional_remaining z ht hT'.le,div_right_comm C d]
    exact div_le_div₀ (by positivity) hu hd he

end RsaFormal.ForceFront.DiskDecision
