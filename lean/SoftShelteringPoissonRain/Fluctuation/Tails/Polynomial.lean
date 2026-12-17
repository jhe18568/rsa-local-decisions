import SoftShelteringPoissonRain.Fluctuation.Tails.Threshold

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

def shellFactor (j : ℕ) := 128*(j:ℝ)+96

def R (m : ℕ) :=
  (1/2:ℝ)^m * (256*(m:ℝ)^3+1216*(m:ℝ)^2+3520*m+5088)

theorem R_difference (j) : R j - R (j+1) = shellFactor j * decayRate j := by
  unfold R shellFactor decayRate
  push_cast
  rw [pow_succ (1/2:ℝ)]
  ring

theorem R_pos (j) : 0 < R j := by unfold R; positivity

theorem rate_nonneg (j) : 0 ≤ decayRate j := by unfold decayRate; positivity

theorem R_limit : Tendsto R atTop (nhds 0) := by
  have h := fun k => tendsto_pow_const_mul_const_pow_of_lt_one k
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have hl := ((((h 3).const_mul 256).add ((h 2).const_mul 1216)).add
    ((h 1).const_mul 3520)).add ((h 0).const_mul 5088)
  simp only [mul_zero,add_zero] at hl
  exact hl.congr' (Eventually.of_forall fun i => by unfold R; ring)

theorem R_series (m : ℕ) :
    HasSum (fun i : ℕ => shellFactor (i+m) * decayRate (i+m)) (R m) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => mul_nonneg (by unfold shellFactor; positivity)
    (rate_nonneg _))]
  have he (k : ℕ) :
      (∑ i ∈ Finset.range k, shellFactor (i+m) * decayRate (i+m)) = R m - R (k+m) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ,ih,← R_difference,Nat.succ_add]
      ring
  simp_rw [he]
  simpa only [Function.comp_def,sub_zero] using
    (tendsto_const_nhds (x := R m)).sub (R_limit.comp (tendsto_add_atTop_nat m))

theorem area_increment (d : ℝ) (j : ℕ) :
    4 * Grid.radius d (j+1)^2 - 4 * Grid.radius d j ^ 2 = d^2 * shellFactor j := by
  unfold Grid.radius shellFactor; push_cast; ring

theorem grid_increment (j : ℕ) :
    ((Grid.sites (4*(j+1)) \ Grid.sites (4*j)).card : ℝ) = 128*j+80 := by
  have hs : Grid.sites (4*j) ⊆ Grid.sites (4*(j+1)) := by
    intro i h; rw [Grid.mem_sites] at *; omega
  rw [Finset.card_sdiff_of_subset hs,Grid.sites_card,Grid.sites_card,Nat.cast_sub (by gcongr; omega)]
  push_cast; ring

end RsaFormal.ForceFront.Fluctuation
