import SoftShelteringPoissonRain.DiskDecision.RingProbe

/-! # Independence is used only for deterministic disjoint pieces of the original rain -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {I : Finset ℕ} {a : ℝ} {z : Point} {f : ℕ → ℕ} {C : ℝ≥0∞}

def allRings (a : ℝ) (z : Point) (I : Finset ℕ) (f : ℕ → ℕ) (X : Sky) :=
  ∀ i ∈ I, alarm a z i (f i) X

theorem rings_meas (a z I f) : Measurable (fun ω => allRings a z I f (raw ω)) :=
  Measurable.forall fun i => measurable_const.imp (alarm_meas _ _ i _)

theorem rings_read (ha : Small a) (f : ℕ → ℕ) {D : Sky} (h : ∀ i ∈ I, supportRing z i ⊆ D) :
    ReadsPart D (allRings a z I f) := by
  intro X
  exact forall_congr' fun i => forall_congr' fun hi => (alarm_reads ha z i (f i)).mono (h i hi) X

theorem independent_alarms (ha : Small a) (z I f) :
    storm {ω | allRings a z I f (raw ω)} =
      ∏ i ∈ I, storm {ω | alarm a z i (f i) (raw ω)} := by
  induction I using Finset.induction_on with
  | empty => simp [allRings]
  | @insert i I hi ih =>
    have he (X) : allRings a z (insert i I) f X ↔
        alarm a z i (f i) X ∧ allRings a z I f X := by simp [allRings]
    simp only [he]
    rw [Finset.prod_insert hi,← ih]
    apply parts (supportRing_meas z i) (alarm_meas _ _ _ _) (rings_meas _ _ _ _)
      (alarm_reads ha _ _ _) (rings_read ha f ?_)
    intro j hj p hp hu
    have hn : i ≠ j := fun he => hi (he.symm ▸ hj)
    rcases lt_or_gt_of_ne hn with h|h
    · exact disjoint_left.mp (supportRing_apart z h) hu hp
    · exact disjoint_left.mp (supportRing_apart z h) hp hu

theorem joint_alarms (ha : RiskBound a C) (z I f) :
    storm {ω | allRings a z I f (raw ω)} * (2:ℝ≥0∞)^(∑ i ∈ I, f i) ≤
      ∏ i ∈ I, riskFactor C i := by
  rw [independent_alarms ha.small,← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod fun i _ => alarm_price ha z i _

theorem inner_independent {n : ℕ} {J : Finset (Fin n)} {y : Fin n} {m T}
    {S : Set (Table (Fin n))} (hs : MeasurableSet S) (ha : Small a)
    (hi : ∀ i ∈ I, 0 < i) :
    storm {ω | batch z (radius 0) J y m T S (raw ω) ∧ allRings a z I f (raw ω)} =
      localMass z (radius 0) J y m T (strictPart S) *
        storm {ω | allRings a z I f (raw ω)} :=
  parts (show MeasurableSet (space (halo z (radius 0))) from
    (ball_meas _ _).preimage measurable_fst) (batch_meas hs _ _ _ _ _ _)
    (rings_meas _ _ _ _) (batch_reads _ _ _ _ _ _ _)
    (rings_read ha _ (fun i h => supportRing_halo _ (hi i h)))

end RsaFormal.ForceFront.DiskDecision
