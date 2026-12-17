import SoftShelteringPoissonRain.Positive.Words

/-! # Lebesgue measure in interarrival coordinates -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Clocks

variable {m : ℕ} {u : Vec m}

def left (u : Vec m) (i : Fin m) := ∑ j ∈ Finset.Iio i, u j
def clock (u : Vec m) (i : Fin m) := ∑ j ∈ Finset.Iic i, u j

theorem clock_eq (u : Vec m) (i) : clock u i = u i + left u i := by
  rw [clock,left,← Finset.Iio_insert,Finset.sum_insert (by simp)]

theorem left_nn (hu : positive u) (i) : 0 ≤ left u i :=
  Finset.sum_nonneg fun j _ => (hu j).le

theorem clock_gt (hu : positive u) (i) : left u i < clock u i := by
  rw [clock_eq]
  exact lt_add_of_pos_left _ (hu i)

theorem left_bound (hu : positive u) {i j} (h : i < j) : clock u i ≤ left u j :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ ht => Finset.mem_Iio.mpr ((Finset.mem_Iic.mp ht).trans_lt h))
    (fun k _ _ => (hu k).le)

theorem clock_mono (hu : positive u) : StrictMono (clock u) :=
  fun _ j h => (left_bound hu h).trans_lt (clock_gt hu j)

theorem clock_pos (hu : positive u) : positive (clock u) :=
  fun i => (left_nn hu i).trans_lt (clock_gt hu i)

theorem clock_ends (hu : positive u) (i) : clock u i ≤ ∑ j, u j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => (hu j).le

theorem left_first (u : Vec (m+1)) : left u 0 = 0 := by
  have he : Finset.Iio (0 : Fin (m+1)) = ∅ := by ext; simp
  rw [left,he,Finset.sum_empty]

theorem left_succ (u : Vec (m+1)) (i : Fin m) : left u i.succ = clock u i.castSucc := by
  have he : Finset.Iio i.succ = Finset.Iic i.castSucc := by
    ext j
    rw [Finset.mem_Iio,Finset.mem_Iic]
    exact Nat.lt_succ_iff
  rw [left,he]; rfl

theorem positive_iff_clock (u : Vec m) :
    positive u ↔ positive (clock u) ∧ StrictMono (clock u) := by
  refine ⟨fun h => ⟨clock_pos h,clock_mono h⟩,fun h i => ?_⟩
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    cases i using Fin.cases with
    | zero => simpa only [clock_eq,left_first,add_zero] using h.1 0
    | succ i =>
      have ht := h.2 (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
      rw [clock_eq _ i.succ,left_succ] at ht
      exact pos_of_lt_add_left ht

theorem clock_cons (s : ℝ) (u : Vec m) :
    clock (Fin.cons s u : Vec (m+1)) = Fin.cons s (fun i => clock u i + s) := by
  funext i
  cases i using Fin.cases with
  | zero => rw [clock_eq,left_first,add_zero,Fin.cons_zero,Fin.cons_zero]
  | succ i =>
    have he {n} (x : Vec n) (j) : clock x j = ∑ l : Fin n, if l ≤ j then x l else 0 := by
      rw [← Finset.sum_filter]
      exact congrArg (fun B => ∑ k ∈ B, x k) (by ext; simp)
    rw [Fin.cons_succ,he,he,Fin.sum_univ_succ]
    simp [add_comm]

theorem clock_meas (m) : Measurable (clock (m := m)) :=
  Measurable.of_eval fun i => Finset.measurable_fun_sum (Finset.Iic i)
    (fun j _ => measurable_pi_apply j)

theorem clock_preserves (m) :
    MeasurePreserving (clock (m := m)) (iidArray (volume : Measure ℝ) m) (iidArray volume m) := by
  induction m with
  | zero =>
    rw [show clock (m := 0) = id from funext fun _ => Subsingleton.elim _ _]
    exact MeasurePreserving.id _
  | succ m ih =>
    refine ⟨clock_meas _,?_⟩
    apply Measure.ext_of_lintegral
    intro f hf
    rw [lintegral_map hf (clock_meas _),rows_integral volume
      (f := fun u => f (clock u)) (hf.comp (clock_meas _)),rows_integral volume hf]
    apply lintegral_congr
    intro s
    have hs : Measurable (fun u : Vec m => f (Fin.cons s u)) := by
      apply hf.comp
      refine Measurable.of_eval fun i => ?_
      cases i using Fin.cases with
      | zero => simp only [Fin.cons_zero]; exact measurable_const
      | succ i => simp only [Fin.cons_succ]; exact measurable_pi_apply _
    have he := ((measurePreserving_add_right (iidArray (volume : Measure ℝ) m)
      (fun _ : Fin m => s)).comp ih).lintegral_comp hs
    simp_rw [clock_cons]
    exact he

end Clocks

end RsaFormal.ForceFront.Positive
