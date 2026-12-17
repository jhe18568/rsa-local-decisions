import SoftShelteringPoissonRain.Saturation.Windows

/-! # Recombination law for deterministic cuts of a locally finite rain -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

private theorem pair_product (μ ν : ℕ → Measure Rain)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow Rain Rain ℕ).symm
      ((Measure.infinitePi μ).prod (Measure.infinitePi ν))
      (Measure.infinitePi (fun i => (μ i).prod (ν i))) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow Rain Rain ℕ
  refine ⟨e.symm.measurable,Measure.eq_infinitePi _ ?_⟩
  intro s t ht
  have hμ : MeasurePreserving s.restrict (Measure.infinitePi μ)
      (Measure.pi (fun i : ↥s => μ i)) :=
    ⟨s.measurable_restrict,Measure.infinitePi_map_restrict μ⟩
  have hν : MeasurePreserving s.restrict (Measure.infinitePi ν)
      (Measure.pi (fun i : ↥s => ν i)) :=
    ⟨s.measurable_restrict,Measure.infinitePi_map_restrict ν⟩
  have h := (MeasurePreserving.symm _ (measurePreserving_arrowProdEquivProdArrow Rain Rain
    (↥s) (fun i => μ i) (fun i => ν i))).comp (hμ.prod hν)
  have he : e.symm ⁻¹' (s:Set ℕ).pi t =
      (fun z : Sample × Sample => fun i : ↥s => (z.1 i,z.2 i)) ⁻¹'
        univ.pi (fun i : ↥s => t i) := by
    ext z
    exact ⟨fun hz i _ => hz i i.2,fun hz i hi => hz ⟨i,hi⟩ trivial⟩
  rw [Measure.map_apply e.symm.measurable (MeasurableSet.pi s.countable_toSet fun i _ => ht i),he]
  exact (h.measure_preimage (MeasurableSet.univ_pi (t := fun i : ↥s => t i)
    fun i => ht i).nullMeasurableSet).trans ((Measure.pi_pi _ _).trans (Finset.prod_attach s (fun i => ((μ i).prod (ν i)) (t i))))

variable (μ : Measure Atom) [IsFiniteMeasureOnCompacts μ] {D : Sky}

omit [IsFiniteMeasureOnCompacts μ] in
theorem restrict_part (i : ℕ) (hd : MeasurableSet D) :
    (part μ i).restrict D = part (μ.restrict D) i := by
  rw [part,part,Measure.restrict_restrict hd,Measure.restrict_restrict (shell_meas i),inter_comm]

def separate (D : Sky) (ω : Sample) := (cut D ω,cut Dᶜ ω)

/-- In particular the future given the entire deterministic past is an
independent fresh rain, also when each side has infinite total intensity. -/
theorem separate_law (hd : MeasurableSet D) :
    MeasurePreserving (separate D) (spray μ)
      ((spray (μ.restrict D)).prod (spray (μ.restrict Dᶜ))) := by
  let f (ω : Sample) := fun i => split D (ω i)
  have hf : MeasurePreserving f (spray μ) (Measure.infinitePi (fun i =>
      (process (part (μ.restrict D) i)).prod (process (part (μ.restrict Dᶜ) i)))) := by
    refine ⟨Measurable.of_eval (fun i => (split_meas hd).comp (measurable_pi_apply i)),?_⟩
    unfold spray f
    rw [Measure.infinitePi_map_pi _ (f := fun _ => split D) (fun _ => split_meas hd)]
    congr 1
    funext i
    rw [(split_law _ hd).map_eq]
    simp only [restrict_part μ i hd,restrict_part μ i hd.compl]
  exact (MeasurePreserving.symm _ (pair_product (fun i => process (part (μ.restrict D) i))
    (fun i => process (part (μ.restrict Dᶜ) i)))).comp hf

theorem paste_separate (D : Sky) (ω : Sample) :
    raw (paste (cut D ω) (cut Dᶜ ω)) = raw ω := by
  rw [raw_paste,raw_cut,raw_cut]
  ext
  simp

theorem recombine_ae (hd : MeasurableSet D) {P : Sky → Prop}
    (hm : MeasurableSet {ω | P (raw ω)}) (hp : ∀ᵐ ω ∂spray μ, P (raw ω)) :
    ∀ᵐ x ∂spray (μ.restrict D), ∀ᵐ y ∂spray (μ.restrict Dᶜ), P (raw (paste x y)) := by
  have he : ∀ᵐ z ∂(spray (μ.restrict D)).prod (spray (μ.restrict Dᶜ)),
      P (raw (paste z.1 z.2)) := by
    rw [← (separate_law μ hd).map_eq,ae_map_iff (p := fun z => P (raw (paste z.1 z.2)))
      (separate_law μ hd).measurable.aemeasurable (hm.preimage paste_meas)]
    simpa only [Function.comp_def,separate,paste_separate] using hp
  exact Measure.ae_ae_of_ae_prod he

end RsaFormal.ForceFront.Saturation
