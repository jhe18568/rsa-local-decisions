import SoftShelteringPoissonRain.Positive.Orders

/-! # The disjoint physical time strips for a fixed chronological order -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Clocks
variable {m : ℕ} {u v : Vec m} {s t : ℝ}

def strip (u : Vec m) (i : Fin m) := Ico (left u i) (clock u i)

def finish (u : Vec m) := ∑ j, u j

theorem finish_nn (h : positive u) : 0 ≤ finish u := Finset.sum_nonneg fun _ _ => (h _).le

theorem in_strip (hu : positive u) {i} (ht : t ∈ strip u i) (j) :
    clock u j ≤ t ↔ j < i := by
  exact ⟨fun h => (clock_mono hu).lt_iff_lt.mp (h.trans_lt ht.2),
    fun h => (left_bound hu h).trans ht.1⟩

theorem strip_disjoint (hu : positive u) : Pairwise (Function.onFun Disjoint (strip u)) := by
  intro i j hn
  apply Set.disjoint_left.mpr
  intro s hi hj
  exact hn (le_antisymm (le_of_not_gt fun e => hj.2.not_ge ((in_strip hu hi j).mpr e))
    (le_of_not_gt fun e => hi.2.not_ge ((in_strip hu hj i).mpr e)))

theorem before_left (hu : positive u) {i} (ht : 0 ≤ t) (h : ∀ j < i, clock u j ≤ t) :
    left u i ≤ t := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    cases i using Fin.cases with
    | zero => rwa [left_first]
    | succ i => exact (left_succ u i).trans_le (h _ Fin.castSucc_lt_succ)

theorem in_some_strip (hu : positive u) (ht : 0 ≤ t) :
    finish u ≤ t ∨ ∃ i, t ∈ strip u i := by
  by_cases h : ∃ j, t < clock u j
  · let A := Finset.univ.filter fun i => t < clock u i
    have hA : A.Nonempty := by simpa [A,Finset.Nonempty]
    let i := A.min' hA
    refine .inr ⟨i,before_left hu ht ?_,(Finset.mem_filter.mp (A.min'_mem hA)).2⟩
    intro j hj
    exact le_of_not_gt fun h' => hj.not_ge (A.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩))
  · push Not at h
    left
    cases m with
    | zero => simpa [finish] using ht
    | succ m =>
      have he : Finset.Iic (Fin.last m) = Finset.univ := by
        ext i; simp [Fin.le_last]
      simpa [clock,he,finish] using h (Fin.last m)

theorem time_strip (hu : positive u) (i) : times (strip u i) = ENNReal.ofReal (u i) := by
  rw [strip,measure_congr Ioo_ae_eq_Ico.symm,times,Measure.restrict_apply' measurableSet_Ioi,
    inter_eq_self_of_subset_left (show Ioo (left u i) (clock u i) ⊆ Ioi 0 from
      fun _ h => lt_of_le_of_lt (left_nn hu i) h.1),Real.volume_Ioo,clock_eq,add_sub_cancel_right]

theorem time_after (hu : positive u) : times (Ici (finish u)) = ⊤ := by
  rw [measure_congr Ioi_ae_eq_Ici.symm,times,Measure.restrict_apply' measurableSet_Ioi,
    inter_eq_self_of_subset_left (show Ioi (finish u) ⊆ Ioi 0 from Ioi_subset_Ioi (finish_nn hu)),
    Real.volume_Ioi]

/-- Test membership is determined by which labels have arrived. -/
def Stable (A : Vec m → Sky) := ∀ ⦃u v⦄, positive u → positive v → ∀ (p : Pose) (s t : ℝ),
  (∀ i, clock u i ≤ s ↔ clock v i ≤ t) → ((p,s) ∈ A u ↔ (p,t) ∈ A v)

theorem ones (m) : positive (1 : Vec m) := fun _ => zero_lt_one

def column (A : Vec m → Sky) (i : Fin m) := {p | (p,left (1 : Vec m) i) ∈ A 1}

def restSet (A : Vec m → Sky) := {p | (p,finish (1 : Vec m)) ∈ A 1}

theorem column_meas {A : Vec m → Sky} (hm : MeasurableSet (A 1)) (i) : MeasurableSet (column A i) :=
  hm.preimage measurable_prodMk_right

theorem rest_meas {A : Vec m → Sky} (hm : MeasurableSet (A 1)) : MeasurableSet (restSet A) :=
  hm.preimage measurable_prodMk_right

theorem Stable.at_strip {A : Vec m → Sky} (h : Stable A) (hu : positive u) (p : Pose) {i}
    (ht : t ∈ strip u i) : (p,t) ∈ A u ↔ p ∈ column A i := by
  have he : left (1 : Vec m) i ∈ strip 1 i := ⟨le_rfl,clock_gt (ones m) _⟩
  exact h hu (ones m) p _ _ fun j => (in_strip hu ht j).trans (in_strip (ones m) he j).symm

theorem Stable.after {A : Vec m → Sky} (h : Stable A) (hu : positive u) (p : Pose)
    (ht : finish u ≤ t) : (p,t) ∈ A u ↔ p ∈ restSet A :=
  h hu (ones m) p _ _ fun j => iff_of_true ((clock_ends hu j).trans ht) (clock_ends (ones m) j)

end Clocks

end RsaFormal.ForceFront.Positive
