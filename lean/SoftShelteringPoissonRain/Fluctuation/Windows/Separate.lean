import SoftShelteringPoissonRain.Fluctuation.Windows.Labels

/-! # Cancellation is a countable sum of fixed-support independence identities -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

variable {S : Scene}

theorem independent {A B : Sky} {p q : Sky → Prop} (ha : MeasurableSet A) (hd : Disjoint A B)
    (hp : MeasurableSet {ω | p (raw ω)}) (hq : MeasurableSet {ω | q (raw ω)})
    (hl : ReadsPart A p) (hr : ReadsPart B q) :
    storm ({ω | p (raw ω)} ∩ {ω | q (raw ω)}) = storm {ω | p (raw ω)} * storm {ω | q (raw ω)} :=
  parts ha (measurableSet_setOfPred.mp hp) (measurableSet_setOfPred.mp hq) hl
    (hr.mono (disjoint_left.mp hd.symm))

namespace Probe

abbrev Pair := Label × Label

def sign (i : Pair) (s : Bool) := (i.1.1 = i.2.1 ↔ s = true)

variable (a b : Probe S)

def apart (i : Pair) := Disjoint (a.region i.1) (b.region i.2)

def joint (i : Pair) := a.bin i.1 ∩ b.bin i.2

def copies (i : Pair) := a.bin i.1 ×ˢ b.bin i.2

theorem independent_bin {i} (hi : a.apart b i) :
    storm (a.joint b i) = (storm.prod storm) (a.copies b i) := by
  rw [copies,Measure.prod_prod]
  exact independent (a.region_meas _) hi (a.bin_meas _) (b.bin_meas _) (a.reads _) (b.reads _)

theorem joint_meas (i) : MeasurableSet (a.joint b i) :=
  (a.bin_meas _).inter (b.bin_meas _)

theorem copies_meas (i) : MeasurableSet (a.copies b i) :=
  (a.bin_meas _).prod (b.bin_meas _)

theorem joint_unique : ∀ᵐ ω ∂storm, ∀ i j, ω ∈ a.joint b i → ω ∈ a.joint b j → i = j := by
  filter_upwards [a.complete,b.complete] with ω ha hb i j hi hj
  exact Prod.ext (ha.2.2 _ _ hi.1 hj.1) (hb.2.2 _ _ hi.2 hj.2)

theorem copies_unique : ∀ᵐ ω ∂storm.prod storm,
    ∀ i j, ω ∈ a.copies b i → ω ∈ a.copies b j → i = j := by
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae a.complete,
    measurePreserving_snd.quasiMeasurePreserving.ae b.complete] with ω ha hb i j hi hj
  exact Prod.ext (ha.2.2 _ _ hi.1 hj.1) (hb.2.2 _ _ hi.2 hj.2)

def group {α : Type} (f : Pair → Set α) (L : Set Pair) := ⋃ i : L, f i.val

theorem mass_group {α : Type} [MeasurableSpace α] {μ : Measure α}
    {f : Pair → Set α} (hm : ∀ i, MeasurableSet (f i))
    (hu : ∀ᵐ ω ∂μ, ∀ i j, ω ∈ f i → ω ∈ f j → i = j) (L : Set Pair) :
    μ (group f L) = ∑' i : L, μ (f i.val) := by
  refine measure_iUnion₀ ?_ (fun i => (hm i.val).nullMeasurableSet)
  intro i j ne
  change μ (f i.val ∩ f j.val) = 0
  suffices ∀ᵐ ω ∂μ, ¬ ω ∈ f i.val ∩ f j.val by simpa using ae_iff.mp this
  filter_upwards [hu] with ω h h'
  exact ne (Subtype.ext (h _ _ h'.1 h'.2))

/-- No independence assertion on a randomly selected pair of domains. -/
theorem cancel {L : Set Pair} (h : ∀ i ∈ L, a.apart b i) :
    storm.real (group (a.joint b) L) = (storm.prod storm).real (group (a.copies b) L) := by
  rw [measureReal_def,measureReal_def,mass_group (a.joint_meas b) (a.joint_unique b),
    mass_group (a.copies_meas b) (a.copies_unique b)]
  exact congrArg ENNReal.toReal (tsum_congr fun i => a.independent_bin b (h _ i.property))

end Probe

end RsaFormal.ForceFront.Fluctuation
