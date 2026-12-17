import SoftShelteringPoissonRain.Positive.Insert

/-! # Conditioning on a deterministic part of the common rain -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local Midpoint Window Late Saturation SoftSheltering Filter

variable {D : Sky} {P Q : Sky → Prop}

abbrev restrictRain (D : Sky) := spray (base.restrict D)

theorem union_meas (hp : Measurable (fun ω => P (raw ω))) :
    Measurable (fun z : Sample × Sample => P (raw z.1 ∪ raw z.2)) := by
  simpa only [Function.comp_def,raw_paste] using hp.comp
    (f := fun z : Sample × Sample => paste z.1 z.2) paste_meas

theorem decompose (hd : MeasurableSet D) (hp : Measurable (fun ω => P (raw ω))) :
    storm {ω | P (raw ω)} =
      (restrictRain D |>.prod (restrictRain Dᶜ)) {z | P (raw z.1 ∪ raw z.2)} := by
  rw [← (separate_law base hd).measure_preimage (union_meas hp).setOf.nullMeasurableSet]
  have he (ω) : raw (cut D ω) ∪ raw (cut Dᶜ ω) = raw ω :=
    (raw_paste _ _).symm.trans (paste_separate D ω)
  simp only [preimage_ofPred_eq,separate,he]

def ReadsPart (D : Sky) (P : Sky → Prop) := ∀ X, P X ↔ P (X ∩ D)

theorem parts (hd : MeasurableSet D) (hp : Measurable (fun ω => P (raw ω)))
    (hq : Measurable (fun ω => Q (raw ω))) (hl : ReadsPart D P) (hr : ReadsPart Dᶜ Q) :
    storm {ω | P (raw ω) ∧ Q (raw ω)} =
      storm {ω | P (raw ω)} * storm {ω | Q (raw ω)} := by
  have hp' : storm {ω | P (raw ω)} = restrictRain D {ω | P (raw ω)} := by
    rw [← (cut_law_raw base hd).measure_preimage hp.setOf.nullMeasurableSet]
    exact congrArg storm (Set.ext fun ω => by simp only [mem_ofPred_eq,mem_preimage,raw_cut]; exact hl _)
  have hq' : storm {ω | Q (raw ω)} = restrictRain Dᶜ {ω | Q (raw ω)} := by
    rw [← (cut_law_raw base hd.compl).measure_preimage hq.setOf.nullMeasurableSet]
    exact congrArg storm (Set.ext fun ω => by simp only [mem_ofPred_eq,mem_preimage,raw_cut]; exact hr _)
  rw [hp',hq',← Measure.prod_prod,
    ← (separate_law base hd).measure_preimage (hp.setOf.prod hq.setOf).nullMeasurableSet]
  exact congrArg storm (Set.ext fun ω => by
    simp only [mem_preimage,mem_prod,separate,mem_ofPred_eq,raw_cut]
    exact and_congr (hl _) (hr _))

theorem finite_split (hd : MeasurableSet D) [IsFiniteMeasure (base.restrict D)]
    (hp : Measurable (fun ω => P (raw ω))) :
    storm {ω | P (raw ω)} = ∫⁻ y, process (base.restrict D) {a | P (pts a ∪ raw y)}
      ∂restrictRain Dᶜ := by
  rw [decompose hd hp,← lintegral_indicator_one (union_meas hp).setOf,
    lintegral_prod_symm _ (measurable_one.indicator (union_meas hp).setOf).aemeasurable]
  apply lintegral_congr
  intro y
  let B := {ω | P (raw ω ∪ raw y)}
  have hb : MeasurableSet B := (union_meas hp).setOf.preimage measurable_prodMk_right
  have he : (fun x => {z : Sample × Sample | P (raw z.1 ∪ raw z.2)}.indicator
      (1 : Sample × Sample → ℝ≥0∞) (x,y)) = B.indicator 1 := by ext; simp [B,indicator]
  rw [he,lintegral_indicator_one hb,← (tag_law (base.restrict D)).measure_preimage hb.nullMeasurableSet]
  simp only [B,preimage_ofPred_eq,raw_tag]

theorem finite_ae (hd : MeasurableSet D) [IsFiniteMeasure (base.restrict D)]
    (hp : Measurable (fun ω => P (raw ω))) (ha : ∀ᵐ ω ∂storm, P (raw ω)) :
    ∀ᵐ y ∂restrictRain Dᶜ, ∀ᵐ a ∂process (base.restrict D), P (pts a ∪ raw y) := by
  have hm : MeasurableSet {z : Sample × Rain | ¬ P (pts z.2 ∪ raw z.1)} := by
    simpa only [preimage_ofPred_eq,raw_tag] using (union_meas hp).not.setOf.preimage
      (f := fun z : Sample × Rain => (tag z.2,z.1)) ((tag_meas.comp measurable_snd).prodMk measurable_fst)
  rw [ae_iff] at ha
  rw [finite_split (P := fun X => ¬ P X) hd hp.not] at ha
  have he := (lintegral_eq_zero_iff (μ := restrictRain Dᶜ)
    (measurable_measure_prodMk_left (ν := process (base.restrict D)) hm)).mp ha
  exact he.mono fun _ h => ae_iff.mpr h

end RsaFormal.ForceFront.Positive
