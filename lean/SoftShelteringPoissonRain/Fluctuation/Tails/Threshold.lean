import SoftShelteringPoissonRain.Fluctuation.Lattice.TwoRoots

/-! # The all-time constants 16⁻⁹ and 44 are sufficient for a fixed body -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Grid

def small (S : Scene) (d t : ℝ) := (risk S d t).toReal ≤ (1/16:ℝ)^9

def start (S : Scene) (d t : ℝ) (m : ℕ) :=
  0 ≤ t ∧ small S d t ∧ 1 ≤ m ∧ 44*d^2*t ≤ m

def decayRate (j : ℕ) := (1+(2*(j:ℝ)+1)^2)*(1/2:ℝ)^j/4

variable {S : Scene} {z d t : ℝ} {m j : ℕ}

theorem budget_small (hd : 0 < d) (hr : enclosing S (d/2)) (ht : 0 ≤ t)
    (h : budget S d t ≤ ENNReal.ofReal ((1/16:ℝ)^9)) : small S d t :=
  ENNReal.toReal_le_of_le_ofReal (by positivity) ((risk_le hd hr ht).trans h)

theorem eventually_small (hd : 0 < d) (hr : enclosing S (d/2)) :
    ∀ᶠ t in atTop, 0 ≤ t ∧ budget S d t < ENNReal.ofReal ((1/16:ℝ)^9) ∧ small S d t := by
  filter_upwards [eventually_ge_atTop (0:ℝ),(budget_limit S d).eventually
    (gt_mem_nhds (show 0 < ENNReal.ofReal ((1/16:ℝ)^9) by positivity))] with t ht h
  exact ⟨ht,h,budget_small hd hr ht h.le⟩

theorem start_exists (hd : 0 < d) (hr : enclosing S (d/2)) : ∃ t m, start S d t m := by
  obtain ⟨t,ht,_,hs⟩ := (eventually_small hd hr).exists
  obtain ⟨m,hm⟩ := exists_nat_gt (44*d^2*t)
  exact ⟨t,m+1,ht,hs,by omega,by push_cast; linarith⟩

theorem start.more (h : start S d t m) (hj : m ≤ j) : start S d t j :=
  ⟨h.1,h.2.1,h.2.2.1.trans hj,h.2.2.2.trans (Nat.cast_le.mpr hj)⟩

theorem threshold (hz : 0 ≤ z) (hj : 0 < j) (h : 44*z ≤ j) :
    z^j / j.factorial ≤ (1/16:ℝ)^j := by
  have hr : 0 < (j:ℝ) := by positivity
  have he := Real.pow_div_factorial_le_exp j hr.le j
  rw [← mul_one (j:ℝ),Real.exp_nat_mul, mul_one] at he
  have hm : z * Real.exp 1 ≤ 1/16 * j := by
    nlinarith only [h,mul_le_mul_of_nonneg_left Real.exp_one_lt_d9.le hz,hz]
  apply le_of_mul_le_mul_left _ (pow_pos hr j)
  calc
    _ = z^j * ((j:ℝ)^j / j.factorial) := by ring
    _ ≤ z^j * Real.exp 1 ^ j := mul_le_mul_of_nonneg_left he (pow_nonneg hz _)
    _ ≤ _ := by rw [← mul_pow,mul_comm ((j:ℝ)^j),← mul_pow]; gcongr

theorem factor (hj : 1 ≤ j) : (8:ℝ)^(j-1)*(1/16:ℝ)^j = (1/2:ℝ)^j/8 := by
  obtain _|j := j
  · omega
  simp only [Nat.add_sub_cancel,pow_succ]
  rw [← mul_assoc,← mul_pow]
  norm_num
  ring

theorem late_small (hp : small S d t) (hj : 1 ≤ j) :
    lateCost (risk S d t).toReal j ≤ (1/2:ℝ)^j/8 := by
  have h := Real.rpow_le_rpow (risk_unit S d t).1 hp
    (show 0 ≤ (j:ℝ)/9 by positivity)
  have he : ((1/16:ℝ)^9)^((j:ℝ)/9) = (1/16:ℝ)^j := by
    rw [← Real.rpow_natCast_mul (by norm_num),show (↑(9:ℕ):ℝ)*(j/9) = j by push_cast; ring,
      Real.rpow_natCast]
  rw [he] at h
  rw [lateCost,← factor hj]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem combined_le (h : start S d t j) : 2*combined S d t j ≤ decayRate j := by
  obtain ⟨ht,hs,hj,hk⟩ := h
  have he := threshold (show 0 ≤ d^2*t by positivity) hj (by linarith only [hk])
  have hf : pathCost (d^2*t) j ≤ (1/2:ℝ)^j/8 := by
    rw [pathCost,← factor hj]; gcongr
  unfold combined decayRate
  linarith only [late_small hs hj,mul_le_mul_of_nonneg_left hf (sq_nonneg (2*(j:ℝ)+1))]



end RsaFormal.ForceFront.Fluctuation
