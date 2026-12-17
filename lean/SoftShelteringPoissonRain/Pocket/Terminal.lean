import SoftShelteringPoissonRain.Pocket.Forecast

/-! # A conditional probability for the original terminal event -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {z : Point} {t : ℝ} {B : Set Sample}

def finalHit (z : Point) := {ω | tau z ω < ⊤}

theorem finalHit_meas (z) : MeasurableSet (finalHit z) :=
  measurableSet_lt (tau_meas z) measurable_const

theorem finalHit_iff {ω : Sample} (h : RegularRain (arena z) plane (raw ω)) :
    ω ∈ finalHit z ↔ struck (arena z) (query z).C (raw ω) := by
  constructor
  · intro hh
    have hf : tau z ω ≠ ⊤ := ne_of_lt hh
    by_contra hn
    have hu := (time_hit h (t := (tau z ω).toReal) ENNReal.toReal_nonneg).mpr
      (fun ⟨p,hp,hc,_⟩ => hn ⟨p,hp,hc⟩)
    rw [ENNReal.ofReal_toReal hf] at hu
    exact (lt_irrefl _ hu)
  · exact fun hs => (terminal_hit h (((query z).hit_seen h).mpr hs)).lt_top

/-- Test the terminal event, including hits before the cut, against
every measurable event of the strict proposal prefix. -/
theorem prefix_final (z : Point) (ht : 0 ≤ t) (hb : MeasurableSet B) :
    (law plane).real ((cut (earlier t) ⁻¹' B) ∩ finalHit z) =
      ∫ x in B, replayChance z (raw x) ∂old plane t := by
  let Z := query z
  let E := {v : Sample × Sample | v.1 ∈ B ∧
    (struck (arena z) Z.C (raw v.1) ∨ v.2 ∈ Z.next (positions (arena z) (raw v.1)))}
  have hm : MeasurableSet E := (hb.preimage measurable_fst).inter
    (((struck_meas _ Z.meas).preimage measurable_fst).union Z.next_joint)
  have he : (cut (earlier t) ⁻¹' B) ∩ finalHit z =ᵐ[law plane]
      separate (earlier t) ⁻¹' E := by
    filter_upwards [regular (arena z) plane_meas] with ω hr
    let x := cut (earlier t) ω
    let y := cut (earlier t)ᶜ ω
    have hu : raw x ∪ raw y = raw ω := (raw_paste _ _).symm.trans (paste_separate _ _)
    have ho : Ordered t (raw x) (raw y) := ⟨(raw_cut _ _).subset.trans inter_subset_right,
      (raw_cut _ _).subset.trans inter_subset_right⟩
    have hh := restart_hit Z.C ho (S := arena z) (hu.symm ▸ hr.1)
    rw [hu] at hh
    exact propext (and_congr_right fun _ => (finalHit_iff hr).trans hh)
  have hv (x : Sample) : (fresh plane t).real (Prod.mk x ⁻¹' E) =
      B.indicator (fun w => replayChance z (raw w)) x := by
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx,replayChance,restart_clock z ht]
      by_cases hs : struck (arena z) Z.C (raw x)
      · rw [ite_eq_left hs,show Prod.mk x ⁻¹' E = univ by ext; simp [E,hx,hs]]
        exact probReal_univ
      · rw [ite_eq_right hs,show Prod.mk x ⁻¹' E = Z.next (positions (arena z) (raw x)) by
          ext; simp [E,hx,hs]]
        rfl
    · simp [preimage,E,hx,indicator]
  rw [measureReal_congr he,measureReal_def,
    (separate_law _ (earlier_meas t)).measure_preimage hm.nullMeasurableSet,
    Measure.prod_apply hm,← integral_toReal (measurable_measure_prodMk_left hm).aemeasurable
      (Eventually.of_forall fun _ => measure_lt_top _ _),← integral_indicator hb]
  exact integral_congr_ae (Eventually.of_forall hv)

theorem history_final (z : Point) (ht : 0 ≤ t) (hb : MeasurableSet[rainHistory t] B) :
    ∫ ω in B, forecast z t ω ∂law plane = (law plane).real (B ∩ finalHit z) := by
  have hb' := (information_order z t).2.2 B hb
  have h : forecast z t =ᵐ[law plane]
      fun ω => replayChance z (raw (cut (earlier t) ω)) := by
    filter_upwards [Saturation.cutoff plane t] with ω hw
    rw [forecast,arrivals,raw_cut,raw_cut]
    exact congrArg (replayChance z) hw.symm
  have hm : MeasurePreserving (cut (earlier t)) (law plane) (old plane t) :=
    cut_law_raw _ (earlier_meas t)
  have hu : B ∩ finalHit z =ᵐ[law plane] (cut (earlier t) ⁻¹' B) ∩ finalHit z :=
    (history_test hb).mono fun _ he => congrArg (· ∧ _) he
  rw [measureReal_congr hu,prefix_final z ht hb',← hm.map_eq,
    setIntegral_map hb' (replayChance_meas z).aestronglyMeasurable hm.measurable.aemeasurable,
    ← setIntegral_congr_set (history_test hb)]
  exact integral_congr_ae (ae_restrict_of_ae h)

end RsaFormal.ForceFront.Pocket
