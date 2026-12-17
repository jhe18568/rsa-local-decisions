import SoftShelteringPoissonRain.Fluctuation.FiniteTime.Identity

/-! # Free spacings on the truncated simplex and the deterministic last gap -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Clock
open Clocks

variable {m : ℕ} {u : Vec m} {t : ℝ}

def domain (m : ℕ) (t : ℝ) := {u : Vec m | finish u < t}

def fill (t : ℝ) (u : Vec m) : Vec (m+1) := Fin.snoc u (t-finish u)

def suffix (r : Seq) (m : ℕ) : Vec (m+1) := fun i => r (m-i.val)

theorem finish_cont (m) : Continuous (finish (m := m)) := by unfold finish; fun_prop

theorem domain_meas (m t) : MeasurableSet (domain m t) :=
  measurableSet_lt (finish_cont _).measurable measurable_const

theorem fill_cont (m t) : Continuous (fill (m := m) t) := by
  refine continuous_pi fun i => ?_
  cases i using Fin.lastCases with
  | last => simp only [fill,Fin.snoc_last]; exact continuous_const.sub (finish_cont _)
  | cast i => simp only [fill,Fin.snoc_castSucc]; exact continuous_apply i

theorem fill_pos (hu : positive u) (ht : finish u < t) : positive (fill t u) := by
  intro i
  cases i using Fin.lastCases with
  | last => simpa only [fill,Fin.snoc_last,sub_pos] using ht
  | cast i => simpa only [fill,Fin.snoc_castSucc] using hu i

theorem finish_cons (s : ℝ) (u : Vec m) : finish (Fin.cons s u : Vec (m+1)) = s+finish u := by
  simp [finish,Fin.sum_univ_succ]

theorem fill_cons (s t : ℝ) (u : Vec m) :
    fill t (Fin.cons s u : Vec (m+1)) = Fin.cons s (fill (t-s) u) := by
  rw [fill,fill,Fin.cons_snoc_eq_snoc_cons,finish_cons,sub_add_eq_sub_sub]

theorem fill_end (u : Vec m) (t) : clock (fill t u) (Fin.last m) = t := by
  have he : Finset.Iic (Fin.last m) = Finset.univ := by ext; simp [Fin.le_last]
  rw [Clocks.clock,he,Fin.sum_univ_castSucc]
  simp only [fill,Fin.snoc_castSucc,Fin.snoc_last,finish,add_sub_cancel]

theorem fill_at (u : Vec m) (t) (i : Fin m) : clock (fill t u) i.castSucc = clock u i := by
  have he {n} (x : Vec n) (j) : clock x j = ∑ l : Fin n, if l ≤ j then x l else 0 := by
    rw [← Finset.sum_filter]; exact congrArg (fun B => ∑ l ∈ B, x l) (by ext; simp)
  rw [he,he,Fin.sum_univ_castSucc]
  simp [fill]

theorem suffix_cons (r : Seq) (m) : Clocks.tail (suffix r (m+1)) = suffix r m := by
  ext i; simp [Clocks.tail,suffix]

theorem domain_int {f : Vec m → ℝ} (hf : Continuous f) (t) :
    IntegrableOn f (domain m t) (iidArray times m) := by
  have hi : IntegrableOn f (Icc 0 (fun _ => t)) (iidArray times m) :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  apply hi.mono_set_ae
  filter_upwards [positive_ae m] with u hu ht
  exact ⟨fun i => (hu i).le,fun i => le_trans (Finset.single_le_sum
    (f := u) (fun i _ => (hu i).le) (Finset.mem_univ i)) (le_of_lt ht)⟩

theorem fubini {f : Vec (m+1) → ℝ} (hf : Integrable f (iidArray times (m+1))) :
    (∫ u, f u ∂iidArray times (m+1)) =
      ∫ s, ∫ v, f (Fin.cons s v) ∂iidArray times m ∂times := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0
  have h : MeasurePreserving e (iidArray times (m+1)) (times.prod (iidArray times m)) :=
    measurePreserving_piFinSuccAbove (fun _ => times) _
  have he : (fun z : ℝ × Vec m => (Fin.cons z.1 z.2 : Vec (m+1))) = e.symm := by
    funext z
    apply e.injective
    rw [e.apply_symm_apply]
    change ((Fin.cons z.1 z.2 : Vec (m+1)) 0,fun j => (Fin.cons z.1 z.2 : Vec (m+1)) ((0 : Fin (m+1)).succAbove j)) = _
    simp
  have h' := h.symm e
  rw [← h'.integral_comp' f]
  have hi := h'.integrable_comp_of_integrable hf
  rw [← he] at hi ⊢
  exact integral_prod _ hi

end Clock

end RsaFormal.ForceFront.Fluctuation
