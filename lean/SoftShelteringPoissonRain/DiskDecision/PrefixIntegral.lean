import SoftShelteringPoissonRain.DiskDecision.CanonicalRows
import SoftShelteringPoissonRain.DiskDecision.Increments

/-! # A comparison integral for weighted complete prefixes and independent exterior tests -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {n : ℕ} {z : Point} {i : ℕ} {y : Fin n} {q : RowT n} {X : Sky}

def designated (z : Point) (i : ℕ) (y : Fin n) (A : Set (RowT n)) : Rule n :=
  fun q X => q ∈ A ∧ prefixRows z i y q X

def withOutside (z : Point) (i : ℕ) (y : Fin n) (A : Set (RowT n)) (P : Sky → Prop) : Rule n :=
  fun q X => designated z i y A q X ∧ RegularRain (arena z) plane (X ∩ space plane) ∧ P X

def voidPrice (z : Point) (i : ℕ) (q : RowT n) :=
  ∏ j ∈ innerList z i q, ENNReal.ofReal (exp
    (-(poseMeasure.real (stage z (radius i) (coords z q) j) * increment (innerList z i q) q j)))

def comparison (z : Point) (i : ℕ) (A : Set (RowT n)) (g : RowT n → ℝ≥0∞) :=
  ∫⁻ q in A, g q * voidPrice z i q ∂iidArray base n

variable {A : Set (RowT n)} {P : Sky → Prop} {g : RowT n → ℝ≥0∞}

theorem designated_borel (z i) (y : Fin n) (ha : MeasurableSet A) :
    (designated z i y A).Borel :=
  (ha.mem.comp measurable_fst).and (prefixRows_borel _ _ _)

theorem canonical_with (z i) (y : Fin n) (ha : MeasurableSet A)
    (hm : Measurable (fun ω => P (raw ω))) : Canonical (withOutside z i y A P) := by
  have hh : MeasurableSet {ω | RegularRain (arena z) plane (raw ω ∩ space plane)} := by
    simpa only [preimage_ofPred_eq,raw_cut] using
      (regular_meas (arena z) plane_meas).preimage (cut_meas
        (show MeasurableSet (space plane) from plane_meas.preimage measurable_fst))
  exact ⟨Measurable.and (designated_borel _ _ _ ha)
    ((hh.mem.and hm).comp measurable_snd),fun _ _ h => h.1.2.2.1.injective.of_comp,
    fun _ hd _ _ _ _ h h' => prefixRows_unique hd h.1.2 h'.1.2⟩

theorem table_indicator (z i) (y : Fin n) (A : Set (RowT n)) (P : Sky → Prop)
    (g : RowT n → ℝ≥0∞) :
    (fun ω => tally (withOutside z i y A P) id g (raw ω)) =ᵐ[storm]
      {ω | P (raw ω)}.indicator (fun ω => tally (designated z i y A) id g (raw ω)) := by
  filter_upwards [plane_regular z] with ω hr
  by_cases hp : P (raw ω)
  · rw [indicator_of_mem (show ω ∈ {x | P (raw x)} from hp)]
    have he : keys (withOutside z i y A P) id (raw ω) = keys (designated z i y A) id (raw ω) := by
      simp [keys,withOutside,hr,hp]
    rw [tally_indicator,tally_indicator,he]
  · rw [indicator_of_notMem (show ω ∉ {x | P (raw x)} from hp)]
    apply empty_tally
    rintro ⟨q,_,hq⟩
    exact hp hq.2.2

theorem read_outside {D : Sky} (hp : ReadsPart Dᶜ P)
    (hq : range q ⊆ D) : P (range q ∪ X) ↔ P X := by
  rw [hp (range q ∪ X),hp X,union_inter_distrib_right,
    (disjoint_compl_right.mono_left hq).inter_eq,empty_union]

theorem inserted_bound (hm : Measurable (fun ω => P (raw ω)))
    (hp : ReadsPart (space (halo z (radius i)))ᶜ P) (A : Set (RowT n)) (y : Fin n) (q : RowT n) :
    insertedMass (withOutside z i y A P) q ≤
      A.indicator (voidPrice z i) q * storm {ω | P (raw ω)} := by
  by_cases ha : q ∈ A
  · rw [indicator_of_mem ha]
    let D := space (halo z (radius i))
    let W := unionSlabs z (radius i) (innerList z i q) q
    let V := fun X : Sky => ∀ p ∈ X, p ∉ W
    have hs : W ⊆ D := slabs_in _ _ _ _
    have hd : MeasurableSet D := (ball_meas _ _).preimage measurable_fst
    have hw : MeasurableSet W := by
      change MeasurableSet (Prod.mk q ⁻¹' {p : RowT n × Atom | p.2 ∈
        unionSlabs z (radius i) (innerList z i q) p.1})
      exact (slabs_meas z (radius i) (innerList z i q)).preimage measurable_prodMk_left
    have hf : IsFiniteMeasure (base.restrict W) :=
      isFiniteMeasure_restrict.mpr (slabs_finite z (radius i) (innerList z i q) q)
    have hv : ReadsPart D V := fun X =>
      ⟨fun h p hx => h p hx.1,fun h p hx hu => h p ⟨hx,hs hu⟩ hu⟩
    have hv' : Measurable (fun x => V (raw x)) := all_marks measurable_id
      (P := fun _ p => p ∉ W) (hw.compl.mem.comp measurable_snd)
    have he : storm {x | V (raw x)} = voidPrice z i q :=
      (Saturation.void_law base hw).trans (increment_product z (radius i) (innerList z i q) q)
    rw [← he,← parts hd hv' hm hv hp]
    apply measure_mono_ae
    filter_upwards [avoids_table q] with ω hr hh
    obtain ⟨⟨_,_,ho,hq⟩,hc,hu⟩ := hh
    have hg := cohort_prefix hc i hq ho
    have hk : range q ⊆ D := fun _ h => (hq.subset h).2.1
    exact ⟨fun p hx hs' => disjoint_left.mp hr hx (hg.no_rain hc p (.inr hx) hs'),
      (read_outside hp hk).mp hu⟩
  · simp [insertedMass,withOutside,designated,ha]

/-- The true prefix is not conditioned on the exterior event. The raw
law factors only after retaining its necessary forbidden-region test. -/
theorem prefix_integral (y : Fin n) (ha : MeasurableSet A) (hg : Measurable g)
    (hm : Measurable (fun ω => P (raw ω))) (hp : ReadsPart (space (halo z (radius i)))ᶜ P) :
    (∫⁻ ω in {x | P (raw x)}, tally (designated z i y A) id g (raw ω) ∂storm) ≤
      comparison z i A g * storm {ω | P (raw ω)} := by
  rw [← lintegral_indicator hm.setOf,← lintegral_congr_ae (table_indicator z i y A P g),
    weighted_insertion (canonical_with z i y ha hm) hg,comparison,← lintegral_indicator ha,
    ← lintegral_mul_const' _ _ (measure_ne_top _ _)]
  apply lintegral_mono
  intro q
  refine (mul_le_mul_right (inserted_bound hm hp A y q) (g q)).trans_eq ?_
  by_cases hh : q ∈ A <;> simp [indicator,hh,mul_assoc]

end RsaFormal.ForceFront.DiskDecision
