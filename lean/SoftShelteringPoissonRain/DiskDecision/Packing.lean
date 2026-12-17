import SoftShelteringPoissonRain.DiskDecision.Tally

/-! # Uniform packing of selected labels and expectations under the true planar law -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


def localTable (z : Point) (X : Sky) :=
  {q ∈ winnersAt (arena z) X | euclid q.1.2 z ≤ 16}

def cap (n : ℕ) := (capacityAt 0 : ℝ≥0∞)^n

theorem cap_finite (n) : cap n ≠ ⊤ := by unfold cap; finiteness

variable {n : ℕ} {z : Point} {X : Sky} {α : Type} {R : Rule n}
  {f : RowT n → α} {g : α → ℝ≥0∞} {A : ℝ≥0∞}

def Rule.Local (R : Rule n) (z : Point) :=
  ∀ q X, R q X → ∀ i, q i ∈ localTable z X

theorem table_limit (hr : RegularRain (arena z) plane X)
    {s : Finset Atom} (hs : (s : Set Atom) ⊆ localTable z X) :
    s.card ≤ capacityAt 0 := by
  let q := fun i : ↥s => i.val
  have hi : Function.Injective q := Subtype.val_injective
  have hh := halo_cap (i := 0) (s := Finset.univ) hr hi
    (fun j => (hs j.2).1) (fun j _ =>
      ⟨(hr.2.2 (hs j.2).1.1).1,by linarith [radius_ge 0,(hs j.2).2]⟩)
  rwa [Finset.card_univ,Fintype.card_coe] at hh

theorem localTable_finite (hr : RegularRain (arena z) plane X) :
    (localTable z X).Finite := by
  by_contra hn
  obtain ⟨s,hs,he⟩ := Set.Infinite.exists_subset_card_eq hn (capacityAt 0 + 1)
  have := table_limit hr hs
  omega

theorem keys_finite (hr : RegularRain (arena z) plane X) (hl : R.Local z)
    (f : RowT n → α) : (keys R f X).Finite := by
  have hf : {q : RowT n | ∀ i, q i ∈ localTable z X}.Finite :=
    Set.Finite.pi' (fun _ => localTable_finite hr)
  exact (hf.subset (t := {q | range q ⊆ X ∧ R q X}) (fun _ h => hl _ _ h.2)).image _

theorem key_limit (hr : RegularRain (arena z) plane X) (hl : R.Local z)
    {m : ℕ} {q : Fin m → RowT n}
    (hq : ∀ i, R (q i) X) (hi : Function.Injective q) : m ≤ capacityAt 0 ^ n := by
  let s := (localTable_finite hr).toFinset
  let p : Fin m → Fin n → ↥s := fun i j =>
    ⟨q i j,(localTable_finite hr).mem_toFinset.mpr (hl _ _ (hq i) j)⟩
  have hp : Function.Injective p := fun i j he =>
    hi (funext fun k => congrArg Subtype.val (congrFun he k))
  have hh := Fintype.card_le_of_injective p hp
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe] at hh
  exact hh.trans (Nat.pow_le_pow_left (table_limit hr (s := s)
    (fun _ h => (localTable_finite hr).mem_toFinset.mp h)) n)

theorem tally_le (hr : RegularRain (arena z) plane X) (hl : R.Local z)
    (h : ∀ q, R q X → g (f q) ≤ A) :
    tally R f g X ≤ cap n * A := by
  by_contra! hu
  obtain ⟨m,q,hq,hi,hb⟩ := lt_tally.mp hu
  have hm : (m:ℝ≥0∞) ≤ cap n := by
    unfold cap
    exact_mod_cast key_limit hr hl (fun i => (hq i).2) hi.of_comp
  apply hb.not_ge
  refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => h _ (hq i).2)).trans ?_
  rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_left hm _

theorem tally_count (hr : RegularRain (arena z) plane X) (hl : R.Local z)
    (f : RowT n → α) :
    tally R f (fun _ => 1) X = (keys R f X).ncard := by
  let := (keys_finite hr hl f).fintype
  rw [tally,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    Set.ncard,Set.encard,ENat.card_eq_coe_natCard,Nat.card_eq_fintype_card,ENat.toNat_natCast]

def average (R : Rule n) (f : RowT n → α) (g : α → ℝ≥0∞) :=
  ∫⁻ ω, tally R f g (raw ω) ∂law plane

theorem average_transfer [MeasurableSpace α] [MeasurableEq α]
    (hR : R.Borel) (hf : Measurable f) (hg : Measurable g) :
    average R f g = ∫⁻ ω, tally R f g (raw ω ∩ space plane) ∂storm := by
  have hp : MeasurePreserving (cut (space plane)) storm (law plane) := by
    rw [← spatial_law plane_meas]
    exact cut_law_raw _ (plane_meas.preimage measurable_fst)
  rw [average,← hp.lintegral_comp (tally_meas hR hf hg)]
  simp only [raw_cut]

/-- Even if the geometric report has only an outer probability bound, the
quantity being integrated on the left is a genuine measurable tally. -/
theorem average_event [MeasurableSpace α] [MeasurableEq α] (hR : R.Borel)
    (hl : R.Local z) (hf : Measurable f) (hg : Measurable g) {E : Set Sample}
    (h : ∀ ω, RegularRain (arena z) plane (raw ω ∩ space plane) →
      ∀ q, R q (raw ω ∩ space plane) → ω ∈ E ∧ g (f q) ≤ A) :
    average R f g ≤ cap n * A * storm E := by
  have he := measurableSet_toMeasurable storm E
  rw [average_transfer hR hf hg,← measure_toMeasurable E,← setLIntegral_const,
    ← lintegral_indicator he]
  apply lintegral_mono_ae
  filter_upwards [plane_regular z] with ω hr
  by_cases ho : ω ∈ toMeasurable storm E
  · rw [indicator_of_mem ho]
    exact tally_le hr hl fun q hq => (h ω hr q hq).2
  · rw [indicator_of_notMem ho,← mul_zero (cap n)]
    exact tally_le hr hl fun q hq => (ho (subset_toMeasurable _ _ (h ω hr q hq).1)).elim

end RsaFormal.ForceFront.DiskDecision
