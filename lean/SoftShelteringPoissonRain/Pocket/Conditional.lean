import SoftShelteringPoissonRain.Pocket.Opening

/-! # Testing the pocket clock on the original past sigma algebra -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {z : Point} {t T : ℝ} {cross : Bool} {x : Sample}

def realized (z : Point) (cross : Bool) (t : ℝ) :=
  {x | sixOnly (layout '' chart z cross (1/48)) z t (raw x)}

theorem realized_meas (z cross t) : MeasurableSet (realized z cross t) :=
  (exists_row (P := before _ z t) (before_meas
    (layout_meas (chart_meas z cross _) (fun _ h => chart_valid le_rfl h)) z t)).setOf

theorem actual_layout (hx : x ∈ realized z cross t)
    (hr : RegularRain (arena z) plane (raw x)) (ho : raw x ⊆ earlier t) :
    ∃ a, Fits z a ∧ origin a ∈ region z cross (gap a) ∧
      present a (seen (arena z) (raw x)) ∧ waiting a (seen (arena z) (raw x)) := by
  obtain ⟨v,hv,he⟩ := hx
  obtain ⟨a,ha,h⟩ := he.1.1
  have h₁ := chart_fits le_rfl ha
  have h₂ : inOrder {layout a} t v := ⟨h.symm,he.1.2⟩
  exact ⟨a,h₁,ha.1,initial_six h₁ hr ho h₂ (exact_row (placed le_rfl _ _) hv he)⟩

def localRate (z : Point) (x : Sample) := ((query z).v (seen (arena z) (raw x))).toReal

theorem rate_meas (z) : Measurable (localRate z) :=
  read_meas _ (f := fun Y => ((query z).v Y).toReal) (query z).v_meas.ennreal_toReal

theorem localRate_pos (hx : x ∈ realized z false t)
    (hr : RegularRain (arena z) plane (raw x)) (ho : raw x ⊆ earlier t) :
    0 < localRate z x := by
  obtain ⟨a,ha,hc,hi,hw⟩ := actual_layout hx hr ho
  rw [localRate,(center_live ha hc (seen_legal hr) hi hw).2]
  exact ha.1.pos

theorem openRate_eq (hx : x ∈ realized z cross t)
    (hr : RegularRain (arena z) plane (raw x)) (ho : raw x ⊆ earlier t) :
    ∃ a, Fits z a ∧ origin a ∈ region z cross (gap a) ∧
      present a (seen (arena z) (raw x)) ∧ waiting a (seen (arena z) (raw x)) ∧
      openRate z x = size a := by
  obtain ⟨a,ha,hc,hi,hw⟩ := actual_layout hx hr ho
  exact ⟨a,ha,hc,hi,hw,by rw [openRate,recover_hole ha (seen_legal hr) hi hw]; rfl⟩

theorem prefix_clock (z : Point) (cross : Bool) (ht : 0 < t) (hT : t ≤ T)
    {B : Set Sample} (hb : MeasurableSet B) :
    law plane {ω | cut (earlier t) ω ∈ B ∩ realized z cross t ∧ ENNReal.ofReal T < clock z cross ω} =
      ∫⁻ x in B ∩ realized z cross t, noArrival (openRate z x) (T-t) ∂old plane t := by
  let A := B ∩ realized z cross t
  have ha : MeasurableSet A := hb.inter (realized_meas _ _ _)
  let E := {v : Sample × Sample | v.1 ∈ A ∧ survives z cross T (raw v.1 ∪ raw v.2)}
  have he : MeasurableSet E := (ha.preimage measurable_fst).inter
    (union_meas (P := survives z cross T) (survives_meas z cross T).mem).setOf
  have h' : {ω | cut (earlier t) ω ∈ A ∧ ENNReal.ofReal T < clock z cross ω} =ᵐ[law plane]
      separate (earlier t) ⁻¹' E := by
    filter_upwards [clock_survives z cross (ht.le.trans hT)] with ω hh
    have eq := (raw_paste _ _).symm.trans (paste_separate (earlier t) ω)
    simp only [mem_ofPred_eq,mem_preimage,E,separate,eq]
    exact propext (and_congr_right fun _ => iff_of_eq hh)
  rw [measure_congr h',(separate_law (intensity plane) (earlier_meas t)).measure_preimage
    he.nullMeasurableSet,Measure.prod_apply he,← lintegral_indicator ha]
  apply lintegral_congr_ae
  filter_upwards [old_regular (arena z) plane_meas t,old_support plane t,
    full_ae t (P := RegularRain (arena z) plane) (regular_meas _ plane_meas)
      (regular _ plane_meas)] with x hx ho hy
  by_cases hh : x ∈ A
  · obtain ⟨a,haa,hc,hi,hw,hv⟩ := openRate_eq hh.2 hx ho
    rw [indicator_of_mem hh,hv,← quiet_law haa.1 ht.le hT]
    apply measure_congr
    filter_upwards [hy,fresh_support plane t] with y hr hs
    exact propext ((and_iff_right hh).trans (survive_iff haa hc hr ⟨ho,hs⟩ hi hw hT))
  · simp [preimage,E,hh,indicator]

theorem condition_on_past (z : Point) (ht : 0 < t) (hT : t ≤ T)
    {B : Set Sample} (hb : MeasurableSet B) :
    law plane {ω | cut (earlier t) ω ∈ B ∩ realized z false t ∧ ENNReal.ofReal T < tau z ω} =
      ∫⁻ x in B ∩ realized z false t, noArrival (localRate z x) (T-t) ∂old plane t := by
  have h := prefix_clock z false ht hT hb
  refine h.trans (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_mem (hb.inter (realized_meas z false t)),
    ae_restrict_of_ae (old_regular (arena z) plane_meas t),
    ae_restrict_of_ae (old_support plane t)] with x hx hr ho
  obtain ⟨a,ha,hc,hi,hw,hv⟩ := openRate_eq hx.2 hr ho
  rw [hv,localRate,(center_live ha hc (seen_legal hr) hi hw).2]
  rfl

end RsaFormal.ForceFront.Pocket
