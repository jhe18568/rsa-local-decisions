import SoftShelteringPoissonRain.Positive.Integral

/-! # One nonnegative tensor and its triangular recurrence -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Clocks
open Real

abbrev Vec (m : ℕ) := Fin m → ℝ

variable {m : ℕ}

def cost (p u : Vec m) := ∑ i, p i * u i

def val (p : Vec m) (d : ℕ → Vec m) (J : Finset ℕ) (u : Vec m) :=
  exp (-(cost p u)) * ∏ j ∈ J, (1 - exp (-(cost (d j) u)))

def H (p : Vec m) (d : ℕ → Vec m) (J : Finset ℕ) :=
  ∫⁻ u, ENNReal.ofReal (val p d J u) ∂iidArray times m

def positive (u : Vec m) := ∀ i, 0 < u i

theorem positive_ae (m) : ∀ᵐ u ∂iidArray times m, positive u := by
  refine ae_all_iff.mpr fun i => ?_
  rw [ae_iff]
  exact Measure.pi_eval_preimage_null (fun _ => times) (i := i)
    (ae_iff.mp (ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))))

theorem cost_nn {p u : Vec m} (hp : ∀ i, 0 ≤ p i) (hu : positive u) :
    0 ≤ cost p u := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hu i).le

theorem val_cont (p : Vec m) (d : ℕ → Vec m) (J : Finset ℕ) :
    Continuous (val p d J) := by unfold val cost; fun_prop

theorem val_nn {p : Vec m} {d : ℕ → Vec m} {J : Finset ℕ} {u : Vec m}
    (hd : ∀ j ∈ J, ∀ i, 0 ≤ d j i) (hu : positive u) : 0 ≤ val p d J u :=
  mul_nonneg (exp_pos _).le (Finset.prod_nonneg fun i hi =>
    sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (cost_nn (hd i hi) hu))))

theorem H_nil (p : Vec 0) (d : ℕ → Vec 0) (J : Finset ℕ) :
    H p d J = if J = ∅ then 1 else 0 := by
  rw [H,iidArray,Measure.pi_of_empty _ (Fin.elim0 : Vec 0),lintegral_dirac]
  by_cases h : J = ∅
  · simp [h,val,cost]
  · obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr h
    simp [val,cost,h,Finset.prod_eq_zero hj]

def tail (p : Vec (m+1)) : Vec m := fun i => p i.succ
def headD (d : ℕ → Vec (m+1)) (i : ℕ) := d i 0
def tailD (d : ℕ → Vec (m+1)) (i : ℕ) := tail (d i)

def inner (p : Vec (m+1)) (d : ℕ → Vec (m+1)) (J : Finset ℕ) (u : Vec m) :=
  ∫⁻ x, ENNReal.ofReal (line (p 0) (cost (tail p) u) (headD d)
    (fun j => cost (tailD d j) u) J x) ∂times

theorem cost_cons (p : Vec (m+1)) (x : ℝ) (u : Vec m) :
    cost p (Fin.cons x u) = p 0 * x + cost (tail p) u := by
  unfold cost
  rw [Fin.sum_univ_succ]
  simp [tail]

theorem val_cons (p : Vec (m+1)) (d : ℕ → Vec (m+1)) (J : Finset ℕ) (x : ℝ) (u : Vec m) :
    val p d J (Fin.cons x u) =
      line (p 0) (cost (tail p) u) (headD d) (fun j => cost (tailD d j) u) J x := by
  simp only [val,cost_cons,line,headD,tailD]

theorem val_joint (p : Vec (m+1)) (d : ℕ → Vec (m+1)) (J : Finset ℕ) :
    Measurable (fun z : ℝ × Vec m => ENNReal.ofReal (val p d J (Fin.cons z.1 z.2))) := by
  apply (val_cont _ _ _).measurable.ennreal_ofReal.comp
  refine Measurable.of_eval fun i => ?_
  cases i using Fin.cases with
  | zero => simp only [Fin.cons_zero]; exact measurable_fst
  | succ i => simp only [Fin.cons_succ]; exact (measurable_pi_apply _).comp measurable_snd

theorem inner_meas (p : Vec (m+1)) (d : ℕ → Vec (m+1)) (J : Finset ℕ) :
    Measurable (inner p d J) := by
  have hm := val_joint p d J
  simp only [val_cons] at hm
  exact hm.lintegral_prod_left'

theorem H_inner (p : Vec (m+1)) (d : ℕ → Vec (m+1)) (J : Finset ℕ) :
    H p d J = ∫⁻ u, inner p d J u ∂iidArray times m := by
  rw [H,rows_integral times (val_cont p d J).measurable.ennreal_ofReal,
    lintegral_lintegral_swap (val_joint p d J).aemeasurable]
  simp only [val_cons,inner]

end Clocks

end RsaFormal.ForceFront.Positive
