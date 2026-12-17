import SoftShelteringPoissonRain.DiskDecision.BeltDepth

/-! # Position budgets for ordinary, auxiliary and possibly filled circumdisks with exponential annular weights -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {n i : ℕ} {y : Fin n} {J : Finset (Fin n)} {S U : Set (Table (Fin n))}
  {A B C : ℝ≥0∞}

theorem weighted_standard (hs : MeasurableSet S) (hy : y ∈ J) (hy' : ∀ j ∈ J, j ≤ y)
    (h : Rated (radius i) J S standard C) (z) :
    weightedIntegral z i y J S ≤ integralFactor n * C := by
  refine weighted_sum fun d hd q hq => ?_
  have hv := h d hd
  rw [standard_bill rfl] at hv
  exact absorb_clocks (weighted_fine hs hy hy' hd z i) hv
    (by have := block_le hq; have := depth_le d (maxLevel d) y 1; unfold levelAt; omega)

theorem weighted_extra (hs : MeasurableSet S) (hy : y ∈ J) (hy' : ∀ j ∈ J, j ≤ y)
    (ha : Rated (radius i) J S standard A) (hb : Rated (radius i) J S weight B)
    (hc : A*B ≤ C^2) (z) : weightedIntegral z i y J S ≤ integralFactor n * C := by
  refine weighted_sum fun d hd q hq => ?_
  have hv := ha d hd
  rw [standard_bill rfl] at hv
  refine le_trans (mul_le_mul_right (pow_le_pow_right₀
    (by norm_num : (1:ℝ≥0∞) ≤ 2) (block_le hq)) _) ?_
  apply square_mono
  rw [mul_pow (inverseBound _)]
  exact (square_comparison (weighted_fine hs hy hy' hd z i) hv (hb _ hd)
    (depth_le _ _ _ _)).trans (mul_le_mul_right hc _)

theorem weighted_late (hs : MeasurableSet S) (hy : y ∈ J) (hy' : ∀ j ∈ J, j ≤ y)
    (ha : Rated (radius i) J S (specific y) A) (hb : Rated (radius i) J S bonus B) (z) :
    weightedIntegral z i y J S ≤ integralFactor n * (A+B) := by
  refine weighted_sum fun d hd q hq => ?_
  have hv := ha d hd
  have hv' := hb d hd
  rw [specific_bill] at hv
  rw [bonus_bill rfl] at hv'
  exact combined_clocks ((Finset.card_le_univ J).trans_eq (Fintype.card_fin n))
    hq (weighted_fine hs hy hy' hd z i) (weighted_coarse hs hy hy' hd z i) hv hv'

/-- The position condition may be enlarged to a Borel set before
insertion. The comparison uses unit increments on all positive times. -/
def PricedAt (i : ℕ) (y : Fin n) (F : Set (Table (Fin n))) (C : ℝ≥0∞) :=
  ∃ S : Set (Table (Fin n)), MeasurableSet S ∧
    (∀ x ∈ F, x ∈ configs (radius i+4) → Spaced x → x ∈ S) ∧
    ∀ J, y ∈ J → (∀ j ∈ J, j ≤ y) → ∀ z, weightedIntegral z i y J S ≤ C

theorem PricedAt.mono (h : PricedAt i y S A) (hc : A ≤ B) : PricedAt i y S B := by
  obtain ⟨E,he,hh,hu⟩ := h
  exact ⟨E,he,hh,fun J hy hj z => (hu J hy hj z).trans hc⟩

theorem PricedAt.iUnion {ι : Type} [Countable ι] {F : ι → Set (Table (Fin n))}
    {C : ι → ℝ≥0∞} (h : ∀ k, PricedAt i y (F k) (C k)) :
    PricedAt i y (⋃ k, F k) (∑' k, C k) := by
  choose E he hf hu using h
  refine ⟨⋃ k, E k,MeasurableSet.iUnion he,?_,?_⟩
  · intro x hx hc hd
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨k,hf k x hk hc hd⟩
  · intro J hy hj z
    exact (weighted_union (A := E) (fun _ hx _ _ => mem_iUnion.mp hx) z y J).trans
      (ENNReal.tsum_le_tsum fun k => hu k J hy hj z)

variable {α : Type} {F : (α → ℝ) → Set (Table (Fin n))} {cost : (α → ℝ) → ℝ≥0∞}

def BeltEstimate (i : ℕ) (y : Fin n) (F : (α → ℝ) → Set (Table (Fin n)))
    (cost : (α → ℝ) → ℝ≥0∞) :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ w, Tiny w ε → PricedAt i y (F w) (C*cost w)

theorem BeltEstimate.iUnion {ι : Type} [Fintype ι] {G : ι → (α → ℝ) → Set (Table (Fin n))}
    (h : ∀ k, BeltEstimate i y (G k) cost) :
    BeltEstimate i y (fun w => ⋃ k, G k w) cost := by
  obtain ⟨ε,hε,C,hC,hu⟩ := finite_constants
    (P := fun k ε C => ∀ w, Tiny w ε → PricedAt i y (G k w) (C*cost w)) h (by
      intro k _ _ hp _ _ he hc w hw
      exact (hp w (hw.mono he)).mono (mul_le_mul_left hc _))
  refine ⟨ε,hε,Fintype.card ι*C,ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hC,?_⟩
  intro w hw
  have he := PricedAt.iUnion (fun k => hu k w hw)
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc] at he
  exact he

end RsaFormal.ForceFront.DiskDecision
