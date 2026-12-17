import SoftShelteringPoissonRain.Fluctuation.LocalPrice.Rows

/-! # Finite-dimensional Poisson lower sums for the actual local complement -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Grid

namespace LocalPrice

def price (S : Scene) (d t : ℝ) (n : ℕ) :=
  Real.exp (-(9*d^2*t)) *
    ((iidArray (slab d t) n).real (closed S d t n) / (n.factorial:ℝ))

variable {S : Scene} {d t : ℝ}

theorem complement_sum (hd : 0 < d) (ht : 0 ≤ t) (S : Scene) :
    HasSum (price S d t) (1 - (risk S d t).toReal) := by
  let A := {a | ¬test S d t (pts a)}
  have hm : MeasurableSet A := on_row (Q := fun X => ¬test S d t X) (test_meas S d t).not.setOf
  let w := fun n : ℕ => ENNReal.ofReal (Real.exp (-(9*d^2*t))) *
    (ENNReal.ofReal (1 / (n.factorial : ℝ)) * iidArray (slab d t) n (closed S d t n))
  have he (n) : (∫⁻ x, A.indicator (1 : Rain → ℝ≥0∞) ⟨n,x⟩ ∂iidArray (slab d t) n) =
      iidArray (slab d t) n (closed S d t n) := by
    rw [← lintegral_indicator_one (closed_meas S d t n)]
    apply lintegral_congr
    intro x
    by_cases ha : ¬test S d t (range x)
    · rw [indicator_of_mem (show (⟨n,x⟩ : Rain) ∈ A from ha),
        indicator_of_mem ((closed_iff _ _ _ _).mpr ha)]; rfl
    · rw [indicator_of_notMem (show (⟨n,x⟩ : Rain) ∉ A from ha),
        indicator_of_notMem (mt (closed_iff _ _ _ _).mp ha)]
  have hw : (∑' n, w n) = process (slab d t) A := by
    rw [process_eq,Measure.smul_apply,slab_mass hd ht,smul_eq_mul,
      ← lintegral_indicator_one hm,tables_integral _ (measurable_one.indicator hm)]
    simp only [w,he,ENNReal.tsum_mul_left]
  have hf : (∑' n, w n) ≠ ⊤ := hw.trans_ne (measure_ne_top _ _)
  have hh (n) : w n ≠ ⊤ := ne_top_of_le_ne_top hf (ENNReal.le_tsum n)
  have hp (n) : (w n).toReal = price S d t n := by
    simp only [w,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (n.factorial:ℝ)),price,measureReal_def]
    ring
  have hi : (∑' n, w n).toReal = 1 - (risk S d t).toReal := by
    rw [hw,← transfer hd S t]
    change storm.real {ω | test S d t (raw ω)}ᶜ = _
    rw [measureReal_compl (test_meas S d t).setOf,probReal_univ]
    rfl
  rw [← hi,ENNReal.tsum_toReal_eq hh]
  exact (ENNReal.summable_toReal hf).hasSum.congr_fun fun n => (hp n).symm

theorem price_nonneg (S : Scene) (d t n) : 0 ≤ price S d t n :=
  mul_nonneg (Real.exp_pos _).le (div_nonneg measureReal_nonneg (Nat.cast_nonneg _))

theorem finite_lower (hd : 0 < d) (ht : 0 ≤ t)
    {f : ℕ → ℝ} (hf : ∀ i, f i ≤ price S d t i) (n : ℕ) :
    (risk S d t).toReal ≤ 1 - ∑ i ∈ Finset.range n, f i := by
  have h := (Finset.sum_le_sum (s := Finset.range n) (fun i _ => hf i)).trans
    (sum_le_hasSum _ (fun i _ => price_nonneg _ _ _ _) (complement_sum hd ht S))
  linarith only [h]

end LocalPrice

end RsaFormal.ForceFront.Fluctuation
