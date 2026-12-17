import SoftShelteringPoissonRain.Rods.Chance

/-! # Conditional law for the projected proposal history, at each prescribed cut -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

open Pocket (information rainHistory information_le forget_info arrivals byTime byTime_meas)
variable {z t : ℝ} {B : Set Sample}

theorem line_union (X Y : Sky) : line (X ∪ Y) = line X ∪ line Y := by
  rw [line,line,line,union_inter_distrib_right,image_union]

theorem void_project (X : Sky) (a b) : voidIn a b X ↔
    ∀ q ∈ winnersAt model (line X), coord q ∉ Ioo a b := by
  constructor
  · rintro h _ ⟨⟨p,⟨hp,hd⟩,rfl⟩,hw⟩
    exact h p ⟨hp,hd,hw⟩
  · exact fun h p hp => h (pin p) ⟨⟨p,⟨hp.1,hp.2.1⟩,rfl⟩,hp.2.2⟩

def observation (t : ℝ) (ω : Sample) := line (raw (arrivals t ω))

abbrev history (t : ℝ) := information (observation t)

theorem history_sub (t) : history t ≤ rainHistory t :=
  forget_info (fun ω => raw (arrivals t ω)) line

theorem history_mono : Monotone history := by
  intro s t h
  have he : observation s = (fun X : Sky => X ∩ byTime s) ∘ observation t := by
    funext ω
    simp only [Function.comp_apply,observation,arrivals,raw_cut]
    ext p
    constructor
    · rintro ⟨q,⟨⟨hq,hs⟩,hd⟩,rfl⟩
      exact ⟨⟨q,⟨⟨hq,(show q.2 ≤ s from hs).trans h⟩,hd⟩,rfl⟩,hs⟩
    · rintro ⟨⟨q,⟨⟨hq,_⟩,hd⟩,rfl⟩,hs⟩
      exact ⟨q,⟨⟨hq,hs⟩,hd⟩,rfl⟩
  rw [history,he]
  exact forget_info _ _

def forecast (z t : ℝ) (ω : Sample) := chance z t (raw (arrivals t ω))

theorem forecast_adapted (z t) : Measurable[history t] (forecast z t) := by
  let g := fun X : Sky => (fresh univ t).real {y |
    ¬ ∀ q ∈ winnersAt model (X ∪ line (raw y)), coord q ∉ Ioo (z-1) z}
  have he : g ∘ observation t = forecast z t := by
    funext ω
    simp only [Function.comp_apply,observation,g,forecast,chance,outcome,hit,void_project,line_union]
  intro S hs
  refine ⟨g ⁻¹' S,?_,by rw [← he]; rfl⟩
  change MeasurableSet ((g ∘ observation t) ⁻¹' S)
  rw [he]
  exact hs.preimage ((chance_meas z t).comp (cut_meas (byTime_meas t)))

theorem observed_cut (t) :
    ∀ᵐ ω ∂storm, raw (arrivals t ω) = raw (cut (Saturation.earlier t) ω) := by
  filter_upwards [Saturation.cutoff univ t] with ω h
  rw [arrivals,raw_cut,raw_cut]
  exact h.symm

theorem forecast_class (z : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂storm,
      (0 < forecast z t ω ↔ upper z (raw (arrivals t ω))) ∧
      (forecast z t ω = 1 ↔ lower z (raw (arrivals t ω))) ∧
      (forecast z t ω ∈ Ioo (0:ℝ) 1 ↔ undecided z (raw (arrivals t ω))) := by
  have ha := (cut_law_raw base (earlier_meas t)).quasiMeasurePreserving.ae (full_continues t)
  filter_upwards [ha,good,clean_ae z,observed_cut t] with ω hh hr hc he
  unfold forecast
  rw [he]
  exact classify ht (hr.sub ((raw_cut _ _).subset.trans inter_subset_left))
    (hc.sub ((raw_cut _ _).subset.trans inter_subset_left)) hh

theorem past_test (ht : MeasurableSet[rainHistory t] B) :
    B =ᵐ[storm] cut (Saturation.earlier t) ⁻¹' B := by
  obtain ⟨A,_,rfl⟩ := ht
  filter_upwards [observed_cut t] with ω hw
  have he : raw (arrivals t ω) = raw (arrivals t (cut (Saturation.earlier t) ω)) := by
    rw [hw,arrivals,raw_cut (byTime t),inter_eq_self_of_subset_left]
    rw [raw_cut]
    exact fun _ h => (show _ < t from h.2).le
  exact congrArg (· ∈ A) he

def terminal (z : ℝ) := {ω | hit z (raw ω)}

theorem conditional (z : ℝ) (hb : MeasurableSet[rainHistory t] B) :
    ∫ ω in B, forecast z t ω ∂storm = storm.real (B ∩ terminal z) := by
  let H := {v : Sample × Sample | v.1 ∈ B ∧ v.2 ∈ outcome z (raw v.1)}
  have hb' := information_le _ B hb
  have hm : MeasurableSet H := (hb'.preimage measurable_fst).inter (outcome_joint z)
  have he : B ∩ terminal z =ᵐ[storm] separate (Saturation.earlier t) ⁻¹' H := by
    filter_upwards [past_test hb] with ω h
    have hu := (raw_paste _ _).symm.trans (paste_separate (Saturation.earlier t) ω)
    exact propext (and_congr (iff_of_eq h) (iff_of_eq (congrArg (hit z) hu.symm)))
  have hh : forecast z t =ᵐ[storm] fun ω => chance z t (raw (cut (Saturation.earlier t) ω)) :=
    (observed_cut t).mono fun _ h => congrArg (chance z t) h
  have hp : MeasurePreserving (cut (Saturation.earlier t)) storm (old univ t) :=
    cut_law_raw _ (earlier_meas t)
  have hf (x) : (fresh univ t).real (Prod.mk x ⁻¹' H) =
      B.indicator (fun w => chance z t (raw w)) x := by
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx,show Prod.mk x ⁻¹' H = outcome z (raw x) by ext; simp [H,hx]]
      rfl
    · simp [preimage,H,hx,indicator]
  have hv : storm.real (B ∩ terminal z) =
      ∫ x in B, chance z t (raw x) ∂old univ t := by
    rw [measureReal_congr he,measureReal_def,
      (separate_law base (earlier_meas t)).measure_preimage hm.nullMeasurableSet,
      Measure.prod_apply hm,← integral_toReal (measurable_measure_prodMk_left hm).aemeasurable
        (Eventually.of_forall fun _ => measure_lt_top _ _),← integral_indicator hb']
    exact integral_congr_ae (Eventually.of_forall hf)
  rw [hv,← hp.map_eq,setIntegral_map hb' (chance_meas z t).aestronglyMeasurable
    hp.measurable.aemeasurable,← setIntegral_congr_set (past_test hb)]
  exact integral_congr_ae (ae_restrict_of_ae hh)

end RsaFormal.ForceFront.Rods
