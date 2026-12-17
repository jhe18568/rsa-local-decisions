import SoftShelteringPoissonRain.DiskDecision.Bayes

/-! # Inclusive sharing of the proposal past and independent continuation of each world -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {t : ℝ} {B : Set Sample}

/-- The future of y, strictly after t, attached to all the proposals of x
through t. Array order inside a shell has no physical significance. -/
def splice (t : ℝ) (x y : Sample) := paste (arrivals t x) (cut (byTime t)ᶜ y)

theorem splice_meas (t) : Measurable (Function.uncurry (splice t)) :=
  paste_meas.comp (((cut_meas (byTime_meas t)).comp measurable_fst).prodMk
    ((cut_meas (byTime_meas t).compl).comp measurable_snd))

theorem splice_raw (t x y) : raw (splice t x y) =
    (raw x ∩ byTime t) ∪ (raw y ∩ (byTime t)ᶜ) := by
  rw [splice,arrivals,raw_paste,raw_cut,raw_cut]

theorem splice_history (t x y) :
    raw (arrivals t (splice t x y)) = raw (arrivals t x) := by
  rw [arrivals,raw_cut,splice_raw,raw_cut]
  ext p
  simp only [mem_inter_iff,mem_union,mem_compl_iff]
  tauto

/-- Equality in law for every measurable event of the *entire* unlabelled
spacetime proposal set. This also covers all RSA observables of that set. -/
theorem splice_law (t) {E : Set Sky} (he : MeasurableSet (raw ⁻¹' E)) :
    ((law plane).prod (law plane)) {u | raw (splice t u.1 u.2) ∈ E} = law plane (raw ⁻¹' E) := by
  have h := (cut_law_raw (intensity plane) (byTime_meas t)).prod
    (cut_law_raw (intensity plane) (byTime_meas t).compl)
  have k := separate_law (intensity plane) (byTime_meas t)
  have hm := (he.preimage paste_meas).nullMeasurableSet
    (μ := (spray ((intensity plane).restrict (byTime t))).prod
      (spray ((intensity plane).restrict (byTime t)ᶜ)))
  refine (h.measure_preimage hm).trans ((k.measure_preimage hm).symm.trans ?_)
  congr 1
  ext ω
  change raw (paste (cut (byTime t) ω) (cut (byTime t)ᶜ ω)) ∈ E ↔ _
  rw [paste_separate]
  rfl

def hitSet (z : Point) := {X | firstTime z (query z).I X < ⊤}

def freshHit (z : Point) (t : ℝ) (x : Sample) :=
  {y | splice t x y ∈ finalHit z}

def freshRate (z : Point) (t : ℝ) (x : Sample) := (law plane).real (freshHit z t x)

theorem freshHit_joint (z t) :
    MeasurableSet {u : Sample × Sample | u.2 ∈ freshHit z t u.1} :=
  (finalHit_meas z).preimage (splice_meas t)

theorem freshHit_meas (z : Point) (t : ℝ) (x : Sample) : MeasurableSet (freshHit z t x) := by
  change MeasurableSet (Prod.mk x ⁻¹' {u : Sample × Sample | u.2 ∈ freshHit z t u.1})
  exact (freshHit_joint z t).preimage measurable_prodMk_left

theorem freshRate_meas (z t) : Measurable (freshRate z t) :=
  (measurable_measure_prodMk_left (ν := law plane) (freshHit_joint z t)).ennreal_toReal

theorem freshRate_history (z t) : Measurable[rainHistory t] (freshRate z t) := by
  let f := fun X : Sky => (law plane).real {y | X ∪ (raw y ∩ (byTime t)ᶜ) ∈ hitSet z}
  let g := fun x => raw (arrivals t x)
  have he : freshRate z t = f ∘ g := by
    ext x
    unfold freshRate
    change (law plane).real {y | raw (splice t x y) ∈ hitSet z} = _
    simp only [Function.comp_apply,f,g,arrivals,splice_raw,raw_cut]
  intro B hb
  refine ⟨f ⁻¹' B,?_,by rw [he]; rfl⟩
  change MeasurableSet ((f ∘ g) ⁻¹' B)
  rw [← he]
  exact hb.preimage (freshRate_meas z t)

theorem prob_sections {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {ρ : Measure α} {ν : Measure β} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    {E : Set (α × β)} (he : MeasurableSet E) :
    (ρ.prod ν).real E = ∫ x, ν.real (Prod.mk x ⁻¹' E) ∂ρ := by
  rw [measureReal_def,Measure.prod_apply he,
    ← integral_toReal (measurable_measure_prodMk_left he).aemeasurable
      (Eventually.of_forall fun _ => measure_lt_top _ _)]
  rfl

theorem splice_test (z : Point) (hb : MeasurableSet[rainHistory t] B) :
    ∫ x in B, freshRate z t x ∂law plane = (law plane).real (B ∩ finalHit z) := by
  have hb' := (information_order z t).2.2 _ hb
  let E := {u : Sample × Sample | u.1 ∈ B ∧ u.2 ∈ freshHit z t u.1}
  have hm : MeasurableSet E := (hb'.preimage measurable_fst).inter (freshHit_joint z t)
  have he : ((law plane).prod (law plane)) E = law plane (B ∩ finalHit z) := by
    obtain ⟨D,_,hD⟩ := hb
    let A := {X : Sky | X ∩ byTime t ∈ D ∧ X ∈ hitSet z}
    have hd (x : Sample) : raw x ∩ byTime t ∈ D ↔ x ∈ B := by
      rw [← raw_cut,← hD]; rfl
    have hk : raw ⁻¹' A = B ∩ finalHit z := Set.ext fun x => and_congr (hd x) Iff.rfl
    have hl : E = {u | raw (splice t u.1 u.2) ∈ A} := by
      ext u
      apply and_congr_left'
      rw [← raw_cut,← hD]
      exact (congrArg (· ∈ D) (splice_history t u.1 u.2)).symm.to_iff
    rw [hl,splice_law t (by rw [hk]; exact hb'.inter (finalHit_meas z)),hk]
  rw [← integral_indicator hb',measureReal_def,← he,← measureReal_def,prob_sections hm]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change B.indicator (freshRate z t) x = (law plane).real (Prod.mk x ⁻¹' E)
  by_cases h : x ∈ B
  · rw [indicator_of_mem h,show Prod.mk x ⁻¹' E = freshHit z t x by ext; simp [E,h]]; rfl
  · simp [preimage,E,h,indicator]

theorem freshRate_eq (z : Point) (ht : 0 ≤ t) :
    freshRate z t =ᵐ[law plane] forecast z t := by
  have hf := (forecast_law z ht (poses_le z t) le_rfl).1
  refine EventuallyEq.trans ?_ hf.symm
  have hi : Integrable (freshRate z t) (law plane) :=
    Integrable.of_bound (freshRate_meas z t).aestronglyMeasurable 1
      (Eventually.of_forall fun ω =>
        (Real.norm_of_nonneg measureReal_nonneg).trans_le measureReal_le_one)
  have ho : Integrable (1 : Sample → ℝ) (law plane) := integrable_const _
  apply ae_eq_condExp_of_forall_setIntegral_eq (information_order z t).2.2
    (ho.indicator (finalHit_meas z)) (fun _ _ _ => hi.integrableOn) _
    (freshRate_history z t).stronglyMeasurable.aestronglyMeasurable
  intro A ha _
  rw [splice_test z ha,setIntegral_indicator (finalHit_meas z)]
  simp only [Pi.one_apply,setIntegral_const,smul_eq_mul,mul_one]

end RsaFormal.ForceFront.DiskDecision
