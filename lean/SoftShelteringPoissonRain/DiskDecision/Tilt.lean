import SoftShelteringPoissonRain.DiskDecision.BeltIntegral

/-! # Paying the first-annulus exponential tilt from the last available rate -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


def smallTilt : ℝ := 1/(32*((capacityAt 0:ℝ)+1))

def tilt (i : ℕ) := if i = 0 then 0 else smallTilt

theorem smallTilt_pos : 0 < smallTilt := by unfold smallTilt; positivity

theorem tilt_bounds (i) : 0 ≤ tilt i ∧ timePower + tilt i * (capacityAt 0 : ℝ) ≤ 1/8 := by
  have h : timePower + smallTilt * (capacityAt 0 : ℝ) ≤ 1/8 := by
    unfold timePower smallTilt
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) (capacityAt 0)]
  unfold tilt
  split
  · norm_num [timePower]
  · exact ⟨smallTilt_pos.le,h⟩

def timePremium := 4 * delayFactor

theorem premium_pos : 0 < timePremium := mul_pos (by norm_num) delay_pos

variable {n i l : ℕ} {z : Point} {y : Fin n} {q : RowT n} {W T : ℝ}

/-- The elapsed time is allowed to be arbitrarily large. -/
theorem eighth_bound (ht : 0 ≤ T) (hW : 0 ≤ W) (hv : baseArea*scale (2*l)*T ≤ W) :
    (1+T)^((1:ℝ)/8) ≤ timePremium * 2^l * exp (W/2) := by
  have ha : 1 ≤ (1+T)^((1:ℝ)/8) := Real.one_le_rpow
    (le_add_of_nonneg_right ht) (by norm_num)
  obtain ⟨m,hm,hu⟩ := exists_nat_pow_near ha (by norm_num : (1:ℝ) < 4)
  have h₁ : epoch m ≤ 1+T := by
    have he := pow_le_pow_left₀ (by positivity) hm 8
    rw [← Real.rpow_mul_natCast (by positivity),show (1:ℝ)/8 * ((8:ℕ):ℝ) = 1 by norm_num,
      Real.rpow_one] at he
    exact he
  rw [pow_succ] at hu
  exact hu.le.trans ((mul_le_mul_of_nonneg_right (delay_cost hW h₁ hv)
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by unfold timePremium; ring))

theorem tilt_cost (i : ℕ) (ht : 0 ≤ T) (hq : ∀ j, (q j).2 ∈ Icc 0 T)
    (hc : (ringSlots z 0 q).card ≤ capacityAt 0) :
    timeWeight (q y).2 * ENNReal.ofReal (exp (tilt i * tableLog z 0 q)) ≤
      ENNReal.ofReal ((1+T)^((1:ℝ)/8)) := by
  have hl := log_nonneg (le_add_of_nonneg_right ht)
  have hh (j) : lateLog (q j) ≤ log (1+T) :=
    log_le_log (add_pos_of_pos_of_nonneg zero_lt_one (hq _).1) (by linarith [(hq j).2])
  have hr : tableLog z 0 q ≤ (capacityAt 0 : ℝ) * log (1+T) := by
    have he := Finset.sum_le_card_nsmul (ringSlots z 0 q) (fun j => lateLog (q j))
      _ (fun j _ => hh j)
    rw [nsmul_eq_mul] at he
    exact he.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hl)
  have hp := add_pos_of_pos_of_nonneg zero_lt_one (hq y).1
  rw [timeWeight,← ENNReal.ofReal_mul (Real.rpow_nonneg hp.le _),
    Real.rpow_def_of_pos hp,← exp_add,Real.rpow_def_of_pos (by positivity : 0 < 1+T)]
  apply ENNReal.ofReal_le_ofReal
  rw [exp_le_exp]
  refine (add_le_add (mul_le_mul_of_nonneg_right (hh y) timePower_pos.le)
    (mul_le_mul_of_nonneg_left hr (tilt_bounds i).1)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (tilt_bounds i).2 hl]

variable {J : Finset (Fin n)} {x : Fin n → Pose} {u : ↥J → ℝ}

theorem cumulative_bounds (hu : ∀ j, 0 ≤ u j) (j : Fin n) :
    innerOnly J (cumulative J u) j ∈ Icc 0 (∑ a, u a) := by
  unfold innerOnly cumulative
  split
  · exact ⟨Finset.sum_nonneg (fun a _ => by split <;> simp [hu]),
      Finset.sum_le_sum fun a _ => by split <;> simp [hu]⟩
  · exact ⟨le_rfl,Finset.sum_nonneg fun a _ => hu a⟩

theorem inner_tilt (i) (y : Fin n) (hu : ∀ j, 0 ≤ u j)
    (hc : (ringSlots z 0 (stampOn x 0)).card ≤ capacityAt 0) :
    innerWeight z y (tilt i) J 1 x (cumulative J u) ≤
      ENNReal.ofReal ((1+∑ j, u j)^((1:ℝ)/8)) := by
  rw [innerWeight,retained,Pi.one_apply,one_mul]
  exact tilt_cost i (Finset.sum_nonneg (fun _ _ => hu _)) (cumulative_bounds hu) hc

end RsaFormal.ForceFront.DiskDecision
