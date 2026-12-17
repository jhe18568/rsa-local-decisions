import SoftShelteringPoissonRain.Fluctuation.Checks.Counterexamples

/-! # A disjoint but anticipative choice of two reads on actual Poisson rain -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Adaptive

open Grid
def silo (x : ℝ) := poses (x,0) 1 ×ˢ Ioo (0:ℝ) 1

def swap (ω : Sample) := raw ω ∩ silo 0 ≠ ∅
def first (ω : Sample) := if swap ω then silo 1 else silo 0
def second (ω : Sample) := if swap ω then silo 0 else silo 1

theorem disjoint_silos : Disjoint (silo 0) (silo 1) := by
  have h : (1:ℝ) ≤ dist ((0,0):Point) (1,0) := by norm_num [Prod.dist_eq,Real.dist_eq]
  exact disjoint_left.mpr fun _ ha hb => disjoint_left.mp (square_disjoint h) ha.1.2 hb.1.2

theorem apart (ω) : Disjoint (first ω) (second ω) := by
  unfold first second
  split
  · exact disjoint_silos.symm
  · exact disjoint_silos

def dry (x : ℝ) := {ω | vacant (poses (x,0) 1) 0 1 (raw ω)}

theorem dry_iff (ω x) : ω ∈ dry x ↔ raw ω ∩ silo x = ∅ :=
  ⟨fun h => eq_empty_iff_forall_notMem.mpr fun _ hx => h _ hx.1 hx.2,
    fun h q hq he => (eq_empty_iff_forall_notMem.mp h q) ⟨hq,he⟩⟩

theorem dry_meas (x) : MeasurableSet (dry x) :=
  ((vacant_meas (poses_meas (x,0) 1) 0).comp
    (f := Prod.mk (1:ℝ)) measurable_prodMk_left).setOf

theorem prob (x) : storm.real (dry x) = Real.exp (-1) := by
  have hp := cell_mass (x,0) 0 (d := 1) (by norm_num)
  simp only [cell,centre_zero,one_pow,ENNReal.ofReal_one] at hp
  rw [dry,measureReal_def,vacant_prob (poses_meas _ _) (poses_bounded _ _) le_rfl
    zero_le_one,measureReal_def,hp,ENNReal.toReal_ofReal (Real.exp_pos _).le]
  simp

theorem anticipative :
    MeasurableSet {ω | raw ω ∩ first ω = ∅} ∧ MeasurableSet {ω | raw ω ∩ second ω = ∅} ∧
    0 < cov {ω | raw ω ∩ first ω = ∅} {ω | raw ω ∩ second ω = ∅} := by
  have h₁ : {ω | raw ω ∩ first ω = ∅} = dry 0 ∪ dry 1 := by
    ext ω; simp only [mem_union,dry_iff,mem_ofPred_eq,first,swap]; by_cases h : raw ω ∩ silo 0 = ∅ <;> simp [h]
  have h₂ : {ω | raw ω ∩ second ω = ∅} = dry 0 ∩ dry 1 := by
    ext ω; simp only [mem_inter_iff,dry_iff,mem_ofPred_eq,second,swap]; by_cases h : raw ω ∩ silo 0 = ∅ <;> simp [h]
  have hi : storm.real (dry 0 ∩ dry 1) = Real.exp (-1) * Real.exp (-1) := by
    have he : storm (dry 0 ∩ dry 1) = storm (dry 0) * storm (dry 1) :=
      independent ((Grid.poses_meas _ _).prod measurableSet_Ioo) disjoint_silos
        (dry_meas 0) (dry_meas 1) (vacant_part _ _ _) (vacant_part _ _ _)
    rw [measureReal_def,he,ENNReal.toReal_mul]; exact congrArg₂ (· * ·) (prob 0) (prob 1)
  rw [h₁,h₂]
  refine ⟨(dry_meas _).union (dry_meas _),(dry_meas _).inter (dry_meas _),?_⟩
  have hh := measureReal_union_add_inter (μ := storm) (s := dry 0) (dry_meas 1)
  rw [hi,prob,prob] at hh
  rw [cov,inter_eq_self_of_subset_right (inter_subset_left.trans subset_union_left),hi,
    show storm.real (dry 0 ∪ dry 1) =
      Real.exp (-1)+Real.exp (-1)-Real.exp (-1)*Real.exp (-1) by linarith]
  have hp : 0 < 1-Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  linarith only [show 0 < Real.exp (-1)^2*(1-Real.exp (-1))^2 by positivity]

end Adaptive

end RsaFormal.ForceFront.Fluctuation
