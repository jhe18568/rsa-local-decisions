import SoftShelteringPoissonRain.DiskDecision.Splice

/-! # Two independent copies of the future, with an identical observed past -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


abbrev Trial := Sample × Sample × Sample
abbrev futures := (law plane).prod (law plane)
abbrev coupled := (law plane).prod futures

def selectPair (i : Bool) (w : Trial) := (w.1,if i then w.2.1 else w.2.2)

def world (t : ℝ) (i : Bool) (w : Trial) :=
  Function.uncurry (splice t) (selectPair i w)

theorem select_law (i) : MeasurePreserving (selectPair i) coupled futures := by
  cases i
  · exact (MeasurePreserving.id _).prod measurePreserving_snd
  · exact (MeasurePreserving.id _).prod measurePreserving_fst

theorem world_meas (t i) : Measurable (world t i) :=
  (splice_meas t).comp (select_law i).measurable

theorem common_past (t i w) :
    raw (arrivals t (world t i w)) = raw (arrivals t w.1) :=
  splice_history t w.1 _

theorem marginal (t i) {E : Set Sky} (he : MeasurableSet (raw ⁻¹' E)) :
    coupled {w | raw (world t i w) ∈ E} = law plane (raw ⁻¹' E) :=
  ((select_law i).measure_preimage
    (he.preimage (splice_meas t)).nullMeasurableSet).trans (splice_law t he)

/-- The actual coverage in either realization is the same RSA functional. -/
def outcome (z : Point) (t : ℝ) (i : Bool) := world t i ⁻¹' finalHit z

theorem outcome_meas (z t i) : MeasurableSet (outcome z t i) :=
  (finalHit_meas z).preimage (world_meas t i)

theorem outcome_marginal (z t i) :
    coupled (outcome z t i) = law plane (finalHit z) :=
  marginal t i (E := hitSet z) (finalHit_meas z)

def asBit {α : Type} (b : Bool) (E : Set α) := if b then E else Eᶜ

def bernoulliMass (b : Bool) (p : ℝ) := if b then p else 1-p

def jointFate (z : Point) (t : ℝ) (a b : Bool) :=
  asBit a (outcome z t true) ∩ asBit b (outcome z t false)

theorem jointFate_meas (z t a b) : MeasurableSet (jointFate z t a b) := by
  have hm (i c) : MeasurableSet (asBit c (outcome z t i)) := by
    cases c
    · exact (outcome_meas z t i).compl
    · exact outcome_meas z t i
  exact (hm _ _).inter (hm _ _)

theorem jointFate_section (z t a b x) :
    Prod.mk x ⁻¹' jointFate z t a b =
      asBit a (freshHit z t x) ×ˢ asBit b (freshHit z t x) := by
  cases a <;> cases b <;> rfl

theorem freshBit (z t x a) :
    (law plane).real (asBit a (freshHit z t x)) = bernoulliMass a (freshRate z t x) := by
  cases a
  · exact (measureReal_compl (μ := law plane) (freshHit_meas z t x)).trans
      (by rw [probReal_univ]; rfl)
  · rfl

variable {t : ℝ}

/-- The continuation kernel assigns the product Bernoulli law to all
four outcomes on a common conull set of shared pasts. -/
theorem independent_fates (z : Point) (ht : 0 ≤ t) :
    ∀ᵐ x ∂law plane, ∀ a b : Bool,
      futures.real (Prod.mk x ⁻¹' jointFate z t a b) =
        bernoulliMass a (forecast z t x) * bernoulliMass b (forecast z t x) := by
  filter_upwards [freshRate_eq z ht] with x hx
  intro a b
  rw [jointFate_section,measureReal_prod_prod,freshBit,freshBit,hx]

/-- Conditional independence tested against every event of the common
history including the rejected proposals. -/
theorem joint_history (z : Point) (ht : 0 ≤ t) {B : Set Sample}
    (hb : MeasurableSet[rainHistory t] B) (a b : Bool) :
    coupled.real ((Prod.fst ⁻¹' B) ∩ jointFate z t a b) =
      ∫ x in B, bernoulliMass a (forecast z t x) * bernoulliMass b (forecast z t x)
        ∂law plane := by
  let D := (Prod.fst ⁻¹' B) ∩ jointFate z t a b
  have h := (information_order z t).2.2 _ hb
  rw [prob_sections ((h.preimage measurable_fst).inter (jointFate_meas _ _ _ _)),
    ← integral_indicator h]
  apply integral_congr_ae
  filter_upwards [independent_fates z ht] with x hx
  change futures.real (Prod.mk x ⁻¹' D) = B.indicator _ x
  by_cases hh : x ∈ B
  · rw [indicator_of_mem hh,show Prod.mk x ⁻¹' D = Prod.mk x ⁻¹' jointFate z t a b by
      ext y; simp [D,hh]]
    exact hx a b
  · simp [preimage,D,hh,indicator]

/-- Disagreement is defined by two opposite terminal fates in two runs. -/
def different (z : Point) (t : ℝ) :=
  jointFate z t true false ∪ jointFate z t false true

def disagreement (z : Point) (t : ℝ) := coupled.real (different z t)

private theorem bits_neq (A B : Prop) : ((A ∧ ¬ B) ∨ (¬ A ∧ B)) ↔ ¬ (A ↔ B) := by tauto

theorem different_iff (z : Point) (t : ℝ) (w : Trial) : w ∈ different z t ↔
    ¬ (world t true w ∈ finalHit z ↔ world t false w ∈ finalHit z) := by
  let A := world t true w ∈ finalHit z
  let B := world t false w ∈ finalHit z
  exact bits_neq A B

theorem different_meas (z t) : MeasurableSet (different z t) :=
  (jointFate_meas _ _ _ _).union (jointFate_meas _ _ _ _)

/-- Probability of genuinely opposite coverage outcomes. -/
theorem disagreement_formula (z : Point) (ht : 0 ≤ t) :
    disagreement z t = 2 * ∫ x, forecast z t x * (1-forecast z t x) ∂law plane := by
  have hd : Disjoint (jointFate z t true false) (jointFate z t false true) :=
    disjoint_left.mpr fun _ h k => k.1 h.1
  rw [disagreement,different,measureReal_union hd (jointFate_meas _ _ _ _),
    prob_sections (jointFate_meas _ _ _ _),prob_sections (jointFate_meas _ _ false true),
    two_mul]
  apply congrArg₂ (· + ·) <;> apply integral_congr_ae <;>
    filter_upwards [independent_fates z ht] with x hx
  · exact hx true false
  · exact (hx false true).trans (mul_comm _ _)

end RsaFormal.ForceFront.DiskDecision
