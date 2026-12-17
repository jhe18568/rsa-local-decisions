import SoftShelteringPoissonRain.DiskDecision.Tally

/-! # Weighted insertion of a canonically ordered tuple from the actual rain -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


/-- Uniqueness here only concerns the complete table at a fixed table
size. Subtuples and the last time are not fixed by the observer. -/
structure Canonical {n : ℕ} (R : Rule n) : Prop where
  measurable : R.Borel
  injective : ∀ q X, R q X → Function.Injective q
  unique : ∀ X, Distinct X → ∀ a b, range a ⊆ X → range b ⊆ X → R a X → R b X → a = b

variable {n : ℕ} {R : Rule n} {X : Sky} {g : RowT n → ℝ≥0∞}

def insertedMass (R : Rule n) (q : RowT n) := storm {ω | R q (range q ∪ raw ω)}

theorem Canonical.inserted_meas (h : Canonical R) : Measurable (insertedMass R) :=
  measurable_measure_prodMk_left (put_test h.measurable).setOf

theorem Canonical.sole (h : Canonical R) (hd : Distinct X) {q} (ha : range q ⊆ X)
    (hr : R q X) (g : RowT n → ℝ≥0∞) : tally R id g X = g q := by
  let p : ↥(keys R id X) := ⟨q,q,⟨ha,hr⟩,rfl⟩
  refine tsum_eq_single p ?_
  rintro ⟨a,b,⟨hb,hb'⟩,rfl⟩ he
  exact (he (Subtype.ext (h.unique _ hd _ _ hb ha hb' hr))).elim

theorem empty_tally (he : ¬ ∃ q, range q ⊆ X ∧ R q X) (g : RowT n → ℝ≥0∞) :
    tally R id g X = 0 := by
  apply ENNReal.tsum_eq_zero.mpr
  rintro ⟨_,q,hq,_⟩
  exact (he ⟨q,hq⟩).elim

theorem Canonical.indicator_sum (h : Canonical R) (hd : Distinct X) (A : Set (RowT n)) (b : ℝ≥0∞) :
    tally R id (A.indicator (fun _ => b)) X =
      if ∃ q, range q ⊆ X ∧ q ∈ A ∧ R q X then b else 0 := by
  by_cases he : ∃ q, range q ⊆ X ∧ q ∈ A ∧ R q X
  · rw [ite_eq_left he]
    obtain ⟨q,hq,ha,hr⟩ := he
    rw [h.sole hd hq hr,indicator_of_mem ha]
  · rw [ite_eq_right he]
    apply ENNReal.tsum_eq_zero.mpr
    rintro ⟨_,q,⟨hq,hr⟩,rfl⟩
    exact indicator_of_notMem (show q ∉ A from fun hx => he ⟨q,hq,hx,hr⟩) _

theorem Canonical.weighted_indicator (h : Canonical R) {A : Set (RowT n)}
    (ha : MeasurableSet A) (c : ℝ≥0∞) :
    (∫⁻ ω, tally R id (A.indicator (fun _ => c)) (raw ω) ∂storm) =
      ∫⁻ q, A.indicator (fun _ => c) q * insertedMass R q ∂iidArray base n := by
  let U : Rule n := fun q X => q ∈ A ∧ R q X
  let E := {ω | ∃ q, range q ⊆ raw ω ∧ U q (raw ω)}
  have hu : U.Borel := (ha.mem.comp measurable_fst).and h.measurable
  have hm : MeasurableSet E := (exists_row hu).setOf
  have he := tuples (G := Distinct) distinct_meas.mem (distinct univ) hu
    (fun _ _ hr => h.injective _ _ hr.2) (fun _ hd _ _ hx hy hr hs =>
      h.unique _ hd _ _ hx hy hr.2 hs.2)
  have hi : (fun ω => tally R id (A.indicator (fun _ => c)) (raw ω)) =ᵐ[storm]
      E.indicator (fun _ => c) := by
    filter_upwards [distinct univ] with ω hd
    exact h.indicator_sum hd _ _
  have hs : Measurable (fun q => storm {ω | U q (range q ∪ raw ω)}) :=
    measurable_measure_prodMk_left (put_test hu).setOf
  rw [lintegral_congr_ae hi,lintegral_indicator_const hm,show storm E = _ from he,
    ← lintegral_const_mul _ hs]
  apply lintegral_congr
  intro q
  by_cases hh : q ∈ A <;> simp [insertedMass,U,hh,indicator]

theorem Canonical.tally_sup (h : Canonical R) (hd : Distinct X) (f : ℕ → RowT n → ℝ≥0∞) :
    tally R id (fun q => ⨆ i, f i q) X = ⨆ i, tally R id (f i) X := by
  by_cases he : ∃ q, range q ⊆ X ∧ R q X
  · obtain ⟨q,hq,hr⟩ := he
    simp only [h.sole hd hq hr]
  · simp [empty_tally he]

/-- The comparison may use any measurable nonnegative weight of the
canonical table. There is no deterministic bound on the observation time. -/
theorem weighted_insertion (h : Canonical R) (hg : Measurable g) :
    (∫⁻ ω, tally R id g (raw ω) ∂storm) =
      ∫⁻ q, g q * insertedMass R q ∂iidArray base n := by
  refine Measurable.ennreal_induction (motive := fun g =>
    (∫⁻ ω, tally R id g (raw ω) ∂storm) =
      ∫⁻ q, g q * insertedMass R q ∂iidArray base n)
    (fun c _ ha => h.weighted_indicator ha c) ?_ ?_ hg
  · intro f k _ hf hk ihf ihg
    have ha (X) : tally R id (f+k) X = tally R id f X + tally R id k X :=
      ENNReal.tsum_add
    simp only [ha,Pi.add_apply,add_mul]
    rw [lintegral_add_left (tally_meas h.measurable measurable_id hf),
      lintegral_add_left (f := fun q => f q * insertedMass R q) (hf.mul h.inserted_meas),ihf,ihg]
  · intro f hm ho ih
    have hl : Monotone (fun i : ℕ => fun x => tally R id (f i) (raw x)) :=
      fun _ _ hij _ => ENNReal.tsum_le_tsum fun _ => ho hij _
    have hr : Monotone (fun i : ℕ => fun q => f i q * insertedMass R q) :=
      fun _ _ hij q => mul_le_mul_left (ho hij q) _
    have he := (distinct univ).mono fun ω hd => h.tally_sup hd f
    simp_rw [ENNReal.iSup_mul]
    rw [lintegral_congr_ae he,lintegral_iSup (fun i => tally_meas h.measurable
      measurable_id (hm i)) hl,lintegral_iSup (f := fun i q => f i q * insertedMass R q)
      (fun i => (hm i).mul h.inserted_meas) hr]
    exact iSup_congr ih

end RsaFormal.ForceFront.DiskDecision
