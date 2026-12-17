import SoftShelteringPoissonRain.Fluctuation.FiniteTime.Series

/-! # Certified subprices for each spatial table at positive finite age -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Clock
open Clocks

variable {m : ℕ} {t : ℝ} {F : Form (m+1)}

def offset (F : Form (m+1)) :=
  upper (reverse F.p) (fun j => reverse (F.d j)) m F.J

def amount (F : Form (m+1)) (t : ℝ) (l : ℕ) :=
  partialPrice (matrix (reverse F.p) (fun j => reverse (F.d j)) m F.J) t
    (offset F) (state m F.J m F.J) (state m F.J 0 ∅) l

def discounted (F : Form (m+1)) (t e : ℝ) (l : ℕ) :=
  if F.live then ENNReal.ofReal (e * amount F t l) else 0

def approx (F : Form (m+1)) (t : ℝ) (l : ℕ) :=
  discounted F t (Real.exp (-(offset F*t))) l

theorem discount_lower (hf : F.Nonneg) (ht : 0 ≤ t) {e : ℝ}
    (he : e ≤ Real.exp (-(offset F*t))) (l) :
    discounted F t e l ≤ value F t := by
  simp only [discounted,value]
  split
  · rw [component_price _ _ le_rfl (Finset.Subset.refl _)]
    exact ENNReal.ofReal_le_ofReal (lower (p := reverse F.p) (d := fun j => reverse (F.d j))
      (fun j h _ _ => hf.2 j h _) le_rfl ht he l)
  · rfl

theorem approx_lower (hf : F.Nonneg) (ht : 0 ≤ t) (l) : approx F t l ≤ value F t :=
  discount_lower hf ht le_rfl _

theorem approx_mono (hf : F.Nonneg) (ht : 0 ≤ t) : Monotone (approx F t) := by
  intro i j h
  simp only [approx,discounted]
  split
  · apply ENNReal.ofReal_le_ofReal
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_succ h))
      (fun _ _ _ => coeff_nonneg ht (shifted_nonneg
        (p := reverse F.p) (d := fun j => reverse (F.d j)) (m := m) (U := F.J)
        (fun j h _ _ => hf.2 j h _) le_rfl) _ _ _)
  · rfl

theorem approx_limit (F : Form (m+1)) (t) :
    Tendsto (approx F t) atTop (nhds (value F t)) := by
  unfold approx discounted value
  by_cases h : F.live
  · simp only [h,ite_true]
    exact ENNReal.tendsto_ofReal (partial_limit _ _ _ _ _)
  · simp [h]

end Clock

end RsaFormal.ForceFront.Fluctuation
