import SoftShelteringPoissonRain.Positive.Gap

/-! # The exact one-column relation in real and extended nonnegative form -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Clocks
open Real
variable {p a : ℝ} {d b : ℕ → ℝ} {J : Finset ℕ}

theorem rate_pos (hp : 0 < p) (hd : ∀ j ∈ J, 0 ≤ d j) :
    0 < rate p d J := add_pos_of_pos_of_nonneg hp (Finset.sum_nonneg hd)

theorem drop {f : ℕ → ℝ} (hf : ∀ j ∈ J, 0 ≤ f j) (i) :
    ∀ j ∈ J.erase i, 0 ≤ f j :=
  fun j h => hf j (Finset.mem_erase.mp h).2

theorem line_integral (hp : 0 < p) (ha : 0 ≤ a)
    (hd : ∀ j ∈ J, 0 ≤ d j) (hb : ∀ j ∈ J, 0 ≤ b j) :
    rate p d J * (∫ x, line p a d b J x ∂times) = line p a d b J 0 +
      ∑ i ∈ J, d i * (∫ x, line p a d b (J.erase i) x ∂times) := by
  have hi (i) (_ : i ∈ J) : Integrable (fun x => d i * line p a d b (J.erase i) x) times :=
    (line_int hp ha (drop hd i) (drop hb i)).const_mul _
  have h₁ := integrable_finsetSum J hi
  have h₂ := (line_int hp ha hd hb).const_mul (rate p d J)
  have hf := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (f := line p a d b J)
    (f' := fun x => (∑ j ∈ J, d j * line p a d b (J.erase j) x) - rate p d J * line p a d b J x)
    (fun x _ => line_deriv _ _ _ _ _ x) (h₁.sub h₂) (line_zero hp ha hd hb)
  rw [integral_sub h₁ h₂,integral_finsetSum J hi] at hf
  simp only [integral_const_mul] at hf
  unfold times
  linarith only [hf]

theorem line_value (hp : 0 < p) (ha : 0 ≤ a)
    (hd : ∀ j ∈ J, 0 ≤ d j) (hb : ∀ j ∈ J, 0 ≤ b j) :
    ENNReal.ofReal (∫ x, line p a d b J x ∂times) =
      ∫⁻ x, ENNReal.ofReal (line p a d b J x) ∂times := by
  refine ofReal_integral_eq_lintegral_ofReal (line_int hp ha hd hb) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
  exact line_nn hd hb _ _ (show 0 < x from hx).le

theorem line_value_nn (hd : ∀ j ∈ J, 0 ≤ d j) (hb : ∀ j ∈ J, 0 ≤ b j) :
    0 ≤ ∫ x, line p a d b J x ∂times := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
  exact line_nn hd hb _ _ (show 0 < x from hx).le

theorem line_relation (hp : 0 < p) (ha : 0 ≤ a)
    (hd : ∀ j ∈ J, 0 ≤ d j) (hb : ∀ j ∈ J, 0 ≤ b j) :
    ENNReal.ofReal (rate p d J) * (∫⁻ x, ENNReal.ofReal (line p a d b J x) ∂times) =
      ENNReal.ofReal (line p a d b J 0) +
      ∑ i ∈ J, ENNReal.ofReal (d i) *
        (∫⁻ x, ENNReal.ofReal (line p a d b (J.erase i) x) ∂times) := by
  have h := congrArg ENNReal.ofReal (line_integral hp ha hd hb)
  have h₁ i hi := mul_nonneg (hd i hi)
    (line_value_nn (p := p) (a := a) (drop hd i) (drop hb i))
  rw [ENNReal.ofReal_mul (rate_pos hp hd).le,line_value hp ha hd hb,
    ENNReal.ofReal_add (line_nn hd hb p a le_rfl) (Finset.sum_nonneg h₁),
    ENNReal.ofReal_sum_of_nonneg h₁] at h
  refine h.trans (congrArg (_ + ·) (Finset.sum_congr rfl fun i hi => ?_))
  rw [ENNReal.ofReal_mul (hd i hi),line_value hp ha (drop hd i) (drop hb i)]

end Clocks

end RsaFormal.ForceFront.Positive
