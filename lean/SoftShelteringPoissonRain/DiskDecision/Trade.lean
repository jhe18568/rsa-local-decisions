import SoftShelteringPoissonRain.DiskDecision.Tile

/-! # Paying all inverse rates with a summable remainder in the maximum contact depth -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {M V B C C' : ℝ≥0∞} {p q W R l L : ℕ}

theorem absorb_clocks (hm : M ≤ V*(B*2^l*16^W)) (hv : V*16^R ≤ C)
    (h : l+q+4*W ≤ 4*R) : M * 2^q ≤ B*C := by
  have he (k : ℕ) : (16:ℝ≥0∞)^k = 2^(4*k) := by rw [pow_mul]; norm_num
  have hu : (2:ℝ≥0∞)^l*2^q*16^W ≤ 16^R := by
    rw [he,he,← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) h
  calc
    _ ≤ V*(B*2^l*16^W) * 2^q := mul_le_mul_left hm _
    _ = B * (V * (2^l*2^q*16^W)) := by ac_rfl
    _ ≤ B * C := mul_le_mul_right ((mul_le_mul_right hu _).trans hv) _

theorem square_comparison (hm : M ≤ V*(B*2^l*16^W)) (hv : V*16^(W+L) ≤ C)
    (hv' : V*16^W ≤ C') (hl : l ≤ L) :
    (M * 2^L)^2 ≤ B^2 * (C*C') := by
  have hm' : M^2 ≤ V^2 * (B^2 * 2^(2*l) * 16^(2*W)) := by
    rw [mul_comm 2 l,mul_comm 2 W,pow_mul,pow_mul,← mul_pow,← mul_pow,← mul_pow]
    exact pow_le_pow_left' hm 2
  have hv'' : V^2 * 16^(W+L+W) ≤ C*C' := by
    rw [pow_add _ (W+L),sq,mul_mul_mul_comm]
    exact mul_le_mul' hv hv'
  rw [mul_pow,← pow_mul]
  exact absorb_clocks hm' hv'' (by omega)

def blockSize (n : ℕ) := 4*n+2

theorem block_pos (n : ℕ) : 0 < blockSize n := by unfold blockSize; omega

theorem block_le {n q L} (h : blockSize n*q ≤ L) : q ≤ L :=
  le_trans (Nat.le_mul_of_pos_left _ (block_pos n)) h

theorem combined_clocks {n N : ℕ} (hn : N ≤ n) (hq : blockSize n*q ≤ L)
    (h₁ : M ≤ V*(B*2^l*16^W)) (h₂ : M ≤ V*(B*2^l*16^(2*N*l)))
    (hv : V*16^(W+l) ≤ C) (hv' : V*16^L ≤ C') :
    M*2^q ≤ B*(C+C') := by
  by_cases he : L ≤ blockSize n*l
  · have hl : q ≤ l := Nat.le_of_mul_le_mul_left (hq.trans he) (block_pos n)
    exact (absorb_clocks h₁ hv (by omega)).trans (mul_le_mul_right le_self_add _)
  · have hl := block_le hq
    have hh := Nat.mul_le_mul_right l hn
    unfold blockSize at he
    rw [add_mul,mul_assoc] at he
    apply le_trans _ (mul_le_mul_right (show C' ≤ C+C' from le_add_self) B)
    apply absorb_clocks h₂ hv'
    rw [mul_assoc 2]
    omega

variable {n m : ℕ} {J : Finset (Fin n)} {y : Fin n} {z : Point} {r T : ℝ}
  {S : Set (Table (Fin n))} {d : Depth (Fin n)}

theorem rate_standard (hs : MeasurableSet S) (hy : y ∈ J) (hd : balancedDepth J d)
    (h : Rated r J S standard C) (z T m) :
    localMass z r J y m T (tile r J S d) * 2^(3*maxLevel d) ≤ binCost J T m * C := by
  have hh := h d hd
  rw [standard_bill rfl] at hh
  apply absorb_clocks (fine_cost hs hy hd z r T m) hh
  have hl : levelAt d (maxLevel d) y ≤ maxLevel d := depth_le _ _ _ _
  omega

theorem rate_pair (hs : MeasurableSet S) (hy : y ∈ J) (hd : balancedDepth J d)
    (h : Rated r J S standard C) (h' : Rated r J S weight C') (z T m) :
    (localMass z r J y m T (tile r J S d) * 2^(maxLevel d))^2 ≤
      (binCost J T m)^2 * (C*C') := by
  have hh := h d hd
  rw [standard_bill rfl] at hh
  exact square_comparison (fine_cost hs hy hd z r T m) hh (h' d hd) (depth_le _ _ _ _)

theorem rate_late (hs : MeasurableSet S) (hy : y ∈ J) (hy' : ∀ i ∈ J, i ≤ y)
    (hd : balancedDepth J d) (h : Rated r J S (specific y) C) (h' : Rated r J S bonus C')
    (hq : blockSize n*q ≤ maxLevel d) (z T m) :
    localMass z r J y m T (tile r J S d) * 2^q ≤ binCost J T m * (C+C') := by
  have hh := h d hd
  have hh' := h' d hd
  rw [specific_bill] at hh
  rw [bonus_bill rfl] at hh'
  exact combined_clocks ((Finset.card_le_univ J).trans_eq (Fintype.card_fin n)) hq
    (fine_cost hs hy hd z r T m) (coarse_cost hs hy hy' hd z r T m) hh hh'

end RsaFormal.ForceFront.DiskDecision
