import SoftShelteringPoissonRain.DiskDecision.Outer

/-! # A finite number of outer annuli pays for all uncharged labels at the first annulus -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

theorem harmonic_blocks (k : ℕ) :
    (k:ℝ)/2 ≤ ∑ i ∈ Finset.range (2^k), 1/((i:ℝ)+1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    let n := 2^k
    have hn : (0:ℝ) < n := by unfold n; positivity
    rw [pow_succ,mul_two,Finset.sum_range_add]
    change ((k+1:ℕ):ℝ)/2 ≤ _ + ∑ i ∈ Finset.range n, 1/((↑(n+i):ℝ)+1)
    have hs : 1/2 ≤ ∑ i ∈ Finset.range n, 1/((↑(n+i):ℝ)+1) := by
      have hh : (1:ℝ)/2 = ∑ _ ∈ Finset.range n, 1/(2*(n:ℝ)) := by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        field_simp
      rw [hh]
      refine Finset.sum_le_sum fun i hi => ?_
      have ht : (i:ℝ)+1 ≤ n := by exact_mod_cast (Finset.mem_range.mp hi)
      rw [Nat.cast_add]
      gcongr
      linarith
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [ih,hs]

theorem harmonic_finite (B : ℝ) :
    ∃ I : Finset ℕ, (∀ i ∈ I, 0 < i) ∧ B ≤ ∑ i ∈ I, 1/((i:ℝ)+1) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2*(B+1))
  refine ⟨(Finset.range (2^k)).erase 0,fun _ h => Nat.pos_of_ne_zero (Finset.mem_erase.mp h).1,?_⟩
  have hh := harmonic_blocks k
  rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr (by positivity : 0 < (2:ℕ)^k))] at hh
  rw [Nat.cast_zero,zero_add,div_one] at hh
  linarith

theorem fractional_count (K N : ℕ) (hK : 0 < K) :
    ∃ I : Finset ℕ, (∀ i ∈ I, 0 < i) ∧
      ∀ m : ℕ, N*m ≤ (∑ i ∈ I, m/(K*(i+1))) + I.card := by
  obtain ⟨I,hi,h⟩ := harmonic_finite ((N:ℝ)*K)
  refine ⟨I,hi,fun m => ?_⟩
  have ht (i : ℕ) :
      ((m:ℝ)/K)*(1/((i:ℝ)+1)) ≤ (↑(m/(K*(i+1))):ℝ) + 1 := by
    have he : (m:ℝ) < K*((i:ℝ)+1)*((↑(m/(K*(i+1))):ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ m (mul_pos hK (Nat.succ_pos i))
    rw [div_mul_div_comm,mul_one,div_le_iff₀ (by positivity)]
    linarith
  have hh := Finset.sum_le_sum (s := I) (fun i _ => ht i)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] at hh
  have he := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (m:ℝ)/K)
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_sum]
  exact le_trans (le_of_eq (by have hk : (K:ℝ) ≠ 0 := by positivity
                               field_simp)) (he.trans hh)

def threshold (m i : ℕ) := m / (weakExponent * shellCap i)

structure Plan (I : Finset ℕ) : Prop where
  outer : ∀ i ∈ I, 0 < i
  pay : ∀ m : ℕ, (16*shellCap 0)*m ≤ (∑ i ∈ I, threshold m i) + I.card

theorem plan_exists : ∃ I, Plan I := by
  have hp : 0 < weakExponent := by unfold weakExponent; positivity
  obtain ⟨I,hi,h⟩ := fractional_count (weakExponent*2048) (16*shellCap 0) (by positivity)
  refine ⟨I,hi,fun m => ?_⟩
  simpa only [threshold,shellCap,mul_assoc] using h m

theorem threshold_budget (m i : ℕ) :
    weakExponent*threshold m i * shellCap i ≤ m := by
  rw [mul_right_comm]
  exact Nat.mul_div_le _ _

end RsaFormal.ForceFront.DiskDecision
