import SoftShelteringPoissonRain.Pocket.Lifetimes

/-! # Guaranteed hits persist until realized and lower bound the true missing coverage -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {z : Point} {t u : ℝ}

def joint (z : Point) (t u : ℝ) := promised z t ∩ {ω | ENNReal.ofReal u < tau z ω}

theorem preserved (ht : 0 ≤ t) (hu : t ≤ u) (z : Point) :
    joint z t u ≤ᵐ[law plane] promised z u := by
  let Z := query z
  filter_upwards [Z.pathwise plane_meas (enclosing_query z),tau_event z (ht.trans hu)] with ω hp hh
  rintro ⟨h,h'⟩
  have hi : snapshot z u (raw ω) ∉ Z.I := hh ▸ h'
  have he : snapshot z t (raw ω) ∈ Z.I ∪ Z.G := .inr h
  have h₁ := hp.1 ht (ht.trans hu) hu
  change Z.sure (snapshot z t (raw ω)) ≤ Z.sure (snapshot z u (raw ω)) at h₁
  by_contra hn
  have hg : snapshot z u (raw ω) ∉ Z.I ∪ Z.G :=
    fun h => h.elim hi hn
  rw [Z.sure_eq,Z.sure_eq,Zone.event,indicator_of_mem he,indicator_of_notMem hg] at h₁
  norm_num at h₁

theorem finite_on_promise (z : Point) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂law plane, ω ∈ promised z t → tau z ω ≠ ⊤ := by
  let Z := query z
  filter_upwards [Z.pathwise plane_meas (enclosing_query z),regular (arena z) plane_meas]
    with ω hp hr
  intro h
  have he : snapshot z t (raw ω) ∈ Z.I ∪ Z.G := .inr h
  obtain ⟨v,hv,hh,_⟩ := ((eventually_ge_atTop t).and hp.2.2).exists
  have h₁ := (hp.1 ht (ht.trans hv) hv).trans_eq hh
  change Z.sure (snapshot z t (raw ω)) ≤ Zone.event Z.I (seen (arena z) (raw ω)) at h₁
  apply terminal_hit hr
  by_contra hn
  rw [Z.sure_eq,Zone.event,Zone.event,indicator_of_mem he,
    indicator_of_notMem (show _ ∉ Z.I from hn)] at h₁
  norm_num at h₁

theorem promised_mass (z : Point) (t : ℝ) :
    (law plane).real (promised z t) =
      now (arena z) plane t (Zone.event (query z).G) := by
  rw [now,expect_event _ _ (query z).G_meas,measureReal_def,measureReal_def,
    ← (cut_law_raw (intensity plane) (earlier_meas t)).measure_preimage
      (seen_meas (arena z) (query z).G_meas).nullMeasurableSet]
  simp only [preimage_ofPred_eq,raw_cut,promised,snapshot,past,law]

theorem terminal_area (z : Point) {W : Set Point} (hw : 0 < volume.real W) :
    (query z).terminal plane = areaMean (arena z) (law plane) W := by
  rw [stationary_area _ z _ hw (stationary_terminal _),← ground_terminal _ plane_meas,
    ground_eq (S := arena z) rfl,Zone.terminal_probability _ plane_meas,target_set,
    hit_probability _ plane_meas (ball_meas _ _),active_all]
  simp

theorem current_area (z : Point) (hu : 0 < u) {W : Set Point} (hw : 0 < volume.real W) :
    (query z).θ plane u = areaMean (arena z) (old plane u) W := by
  rw [stationary_area _ z _ hw (fun w => stationary_prefix _ w hu),← ground_current _ plane_meas z hu,
    ground_eq (S := arena z) rfl,current_eq _ plane_meas (ball_meas _ _) hu,
    Zone.θ,now,expect_event _ _ (query z).I_meas,← target_set]
  exact measureReal_congr ((old_regular (arena z) plane_meas u).mono fun _ h =>
    propext ((query z).hit_seen h))

theorem known_part (z : Point) (ht : 0 ≤ t) (hu : 0 < u) (hle : t ≤ u)
    {W : Set Point} (hw : 0 < volume.real W) :
    (law plane).real (joint z t u) ≤ (law plane).real (promised z u) ∧
    (law plane).real (promised z u) ≤
      areaMean (arena z) (law plane) W - areaMean (arena z) (old plane u) W := by
  refine ⟨ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (preserved ht hle z)),?_⟩
  rw [promised_mass,← terminal_area z hw,← current_area z hu hw]
  exact ((query z).actual_bounds plane_meas (enclosing_query z) hu.le).2.2.1

end RsaFormal.ForceFront.Pocket
