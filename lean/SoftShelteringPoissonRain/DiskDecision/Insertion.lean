import SoftShelteringPoissonRain.DiskDecision.Selection

/-! # Cost of an arbitrary selected tuple and a measurable forbidden region -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {n : ℕ} {A : Set (RowT n)} {W : RowT n → Sky} {B D : Sky}

/-- The listed labels themselves may be in the forbidden region.
Every other original proposal in it is ruled out. -/
def evidence (A : Set (RowT n)) (W : RowT n → Sky) (x : RowT n) (X : Sky) :=
  x ∈ A ∧ ∀ p ∈ X, p ∈ W x → p ∈ range x

def occurs (A : Set (RowT n)) (W : RowT n → Sky) (X : Sky) :=
  ∃ x, range x ⊆ X ∧ evidence A W x X

def ForbiddenMeas (W : RowT n → Sky) := MeasurableSet {z : RowT n × Atom | z.2 ∈ W z.1}

theorem evidence_meas (ha : MeasurableSet A) (hw : ForbiddenMeas W) :
    Measurable (fun z : RowT n × Sample => evidence A W z.1 (raw z.2)) := by
  exact (ha.mem.comp measurable_fst).and (all_marks measurable_snd
    (P := fun z p => p ∈ W z.1 → p ∈ range z.1)
    ((hw.mem.comp (measurable_fst.fst.prodMk measurable_snd)).imp
      (Measurable.exists fun i => (measurableSet_eq_fun
        ((measurable_pi_apply i).comp measurable_fst.fst) measurable_snd).mem)))

theorem occurs_meas (ha : MeasurableSet A) (hw : ForbiddenMeas W) :
    Measurable (fun ω => occurs A W (raw ω)) :=
  exists_row (evidence_meas ha hw)

theorem occurs_reads (ha : ∀ x ∈ A, range x ⊆ D) (hw : ∀ x ∈ A, W x ⊆ D) :
    ReadsPart D (occurs A W) := by
  intro X
  constructor
  · rintro ⟨x,hx,h,h'⟩
    exact ⟨x,subset_inter hx (ha x h),h,fun p hp => h' p hp.1⟩
  · rintro ⟨x,hx,h,h'⟩
    exact ⟨x,hx.trans inter_subset_left,h,fun p hp he => h' p ⟨hp,hw x h he⟩ he⟩

theorem insertion (ha : MeasurableSet A) (hw : ForbiddenMeas W)
    (hi : ∀ x ∈ A, Function.Injective x)
    (hb : Bornology.IsBounded B) (hs : ∀ x ∈ A, range x ⊆ B)
    (hf : ∀ x ∈ A, base (W x) ≠ ⊤) :
    storm {ω | occurs A W (raw ω)} ≤
      ∫⁻ x in A, ENNReal.ofReal (exp (-base.real (W x))) ∂iidArray base n := by
  rw [← lintegral_indicator ha]
  refine (tuples_le (evidence_meas ha hw) (fun x _ h => hi x h.1)
    hb (fun x _ h => hs x h.1)).trans (lintegral_mono fun x => ?_)
  by_cases h : x ∈ A
  · have hm : MeasurableSet (W x) := hw.preimage (measurable_prodMk_left (x := x))
    have hh : IsFiniteMeasure (base.restrict (W x)) := isFiniteMeasure_restrict.mpr (hf x h)
    rw [indicator_of_mem h,← Saturation.void_law base hm]
    apply measure_mono_ae
    filter_upwards [avoids_table x] with ω hω he
    exact fun p hp hw => disjoint_left.mp hω hp (he.2 p (.inr hp) hw)
  · simp [evidence,h,indicator]

/-- The exterior factor is applied only to deterministic disjoint
observation regions. No independence of accepted configurations is used. -/
theorem with_exterior {P : Sky → Prop} (ha : MeasurableSet A) (hw : ForbiddenMeas W)
    (hd : MeasurableSet D) (hs : ∀ x ∈ A, range x ⊆ D) (hv : ∀ x ∈ A, W x ⊆ D)
    (hp : Measurable (fun ω => P (raw ω))) (hr : ReadsPart Dᶜ P) :
    storm {ω | occurs A W (raw ω) ∧ P (raw ω)} =
      storm {ω | occurs A W (raw ω)} * storm {ω | P (raw ω)} :=
  parts hd (occurs_meas ha hw) hp (occurs_reads hs hv) hr

end RsaFormal.ForceFront.DiskDecision
