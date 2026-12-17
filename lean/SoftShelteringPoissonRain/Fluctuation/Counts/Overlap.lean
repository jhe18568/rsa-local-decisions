import SoftShelteringPoissonRain.Fluctuation.Counts.Multiplicity

/-! # Discrete overlap fractions equal the continuous square covariogram at grid offsets -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Grid ProbabilityTheory

namespace Counts

def weight (n : ℕ) (i : Site) := (many n i:ℝ) / (n:ℝ)^2

variable {d : ℝ} {n : ℕ}

theorem weight_unit (n i) : weight n i ∈ Icc (0:ℝ) 1 := by
  refine ⟨by unfold weight; positivity,div_le_one_of_le₀ ?_ (sq_nonneg _)⟩
  rw [many_eq,sq,Nat.cast_mul]; gcongr <;> omega

theorem line_alpha (hd : 0 < d) (hn : 0 < n) (a : ℤ) :
    tent (n*d) (a*d) = ((n-a.natAbs:ℕ):ℝ) / n := by
  have h : |(a:ℝ)| = (a.natAbs:ℝ) := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [tent,abs_mul,h,abs_of_pos hd,mul_div_mul_right _ _ hd.ne']
  rcases le_total a.natAbs n with he|he
  · rw [Nat.cast_sub he,max_eq_left (sub_nonneg.mpr ((div_le_one hp).mpr (by exact_mod_cast he)))]
    field_simp
  · rw [Nat.sub_eq_zero_of_le he,Nat.cast_zero,zero_div,
      max_eq_right (sub_nonpos.mpr ((one_le_div hp).mpr (by exact_mod_cast he)))]

theorem weight_eq (hd : 0 < d) (hn : 0 < n) (z i) :
    weight n i = alpha (Grid.square z (n*d)) (centre 0 d i) := by
  rw [square_alpha _ _ (by positivity)]
  simp only [centre,Prod.fst_zero,Prod.snd_zero,zero_add,line_alpha hd hn,weight,many_eq,
    Nat.cast_mul,div_mul_div_comm,sq]

theorem line_limit (a : ℤ) :
    Tendsto (fun n : ℕ => ((n-a.natAbs:ℕ):ℝ)/n) atTop (nhds 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_const_nhds (x := (a.natAbs:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop a.natAbs,eventually_gt_atTop (0:ℕ)] with n hn hn'
  rw [Nat.cast_sub hn]
  field_simp

theorem weight_limit (i : Site) : Tendsto (fun n => weight n i) atTop (nhds 1) := by
  simpa only [weight,many_eq,Nat.cast_mul,sq,div_mul_div_comm,one_mul]
    using (line_limit i.1).mul (line_limit i.2)

theorem finite_formula (S : Scene) (T) (hd : 0 < d) (z) (n : ℕ) :
    countUnit S T (n*d) z = weighted S T d (weight n) := by
  rw [countUnit,variance_cells S T hd z n,count_pairs n (cellCov S T d),weighted,mul_pow]
  simp only [weight,div_mul_eq_mul_div,tsum_div_const,div_div]

theorem count_square (S : Scene) (T) (hd : 0 < d) (z) (hn : 0 < n) :
    variance (N S T (n*d) z) storm / volume.real (Grid.square z (n*d)) =
      (∑' i : Site, alpha (Grid.square z (n*d)) (centre 0 d i) * cellCov S T d i) / d^2 := by
  rw [square_real z (by positivity)]
  simp_rw [← weight_eq hd hn]
  exact finite_formula S T hd z n

end Counts

end RsaFormal.ForceFront.Fluctuation
