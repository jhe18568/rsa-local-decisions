import SoftShelteringPoissonRain.DiskDecision.BeltPoses

/-! # Both inverse-rate products in the tilted annular integral, then summation of all contact depths -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {n i l : ℕ} {z : Point} {y : Fin n} {J : Finset (Fin n)}
  {d : Depth (Fin n)} {S : Set (Table (Fin n))} {C : ℝ≥0∞}

theorem table_level (hd : balancedDepth J d) (hy : y ∈ J)
    (hy' : ∀ j ∈ J, j ≤ y) (z i) :
    ∀ x ∈ beltPoses z i J (tile (radius i) J S d), ∀ j ∈ J,
      baseArea * scale (2*levelAt d (maxLevel d) y) ≤ positionRates z i x j := by
  intro x hx j hj
  exact last_rate hd hx.1.1.2.2 rfl hy (core_bound hx.2.1 hy) _ (hy' _ hj)

theorem weighted_fine (hs : MeasurableSet S) (hy : y ∈ J)
    (hy' : ∀ j ∈ J, j ≤ y) (hd : balancedDepth J d) (z i) :
    weightedIntegral z i y J (tile (radius i) J S d) ≤
      volume (tile (radius i) J S d) * (inverseBound n * 2^levelAt d (maxLevel d) y *
        16^(demand weight d (maxLevel d))) := by
  have he : (∑ j ∈ J, clockCost d (maxLevel d) j) = demand weight d (maxLevel d) := by
    rw [cost_split]
    exact Finset.sum_subset (Finset.subset_univ _) (fun _ _ hj => depth_zero_outside hd hj _)
  rw [← he]
  refine weighted_volume (tile_meas hs _ _ _) ?_ (table_level hd hy hy' _ _) y
  intro x hx j hj
  exact stage_rate hd hx.1.1.2.2 rfl hj (core_bound hx.2.1 hj) z

theorem weighted_coarse (hs : MeasurableSet S) (hy : y ∈ J)
    (hy' : ∀ j ∈ J, j ≤ y) (hd : balancedDepth J d) (z i) :
    weightedIntegral z i y J (tile (radius i) J S d) ≤
      volume (tile (radius i) J S d) * (inverseBound n * 2^levelAt d (maxLevel d) y *
        16^(2*J.card*levelAt d (maxLevel d) y)) := by
  have he : (∑ _j ∈ J, 2*levelAt d (maxLevel d) y) = 2*J.card*levelAt d (maxLevel d) y := by
    rw [Finset.sum_const,smul_eq_mul]; ring
  rw [← he]
  exact weighted_volume (w := fun _ => 2*levelAt d (maxLevel d) y) (tile_meas hs _ _ _)
    (table_level hd hy hy' z i) (table_level hd hy hy' z i) y

theorem weighted_union {ι : Type} [Countable ι] {A : ι → Set (Table (Fin n))}
    (h : ∀ x ∈ S, x ∈ configs (radius i+4) → separatedTable x → ∃ k, x ∈ A k) (z y J) :
    weightedIntegral z i y J S ≤ ∑' k, weightedIntegral z i y J (A k) := by
  have he : beltPoses z i J S ⊆ ⋃ k, beltPoses z i J (A k) := by
    intro x hx
    have hh : relative z x ∈ configs (radius i+4) := by
      intro j
      rw [relative,← show ∀ a : Point, len a = euclid a 0 from fun _ => rfl,len_sub]
      exact (hx.2.1.1 j).2.le
    obtain ⟨k,hk⟩ := h _ hx.1.1 hh hx.1.2
    exact mem_iUnion.mpr ⟨k,⟨hk,hx.1.2⟩,hx.2⟩
  exact (lintegral_mono_set he).trans (lintegral_iUnion_le _ _)

def integralFactor (n) := inverseBound n * blockPrice n

theorem integralFactor_finite (n) : integralFactor n ≠ ⊤ :=
  ENNReal.mul_ne_top (inverseBound_finite _) (block_finite _)

theorem weighted_sum
    (h : ∀ d, balancedDepth J d → ∀ q, blockSize n*q ≤ maxLevel d →
      weightedIntegral z i y J (tile (radius i) J S d) * 2^q ≤ inverseBound n * C) :
    weightedIntegral z i y J S ≤ integralFactor n * C := by
  let B := fun q (v : Code n q) =>
    if balancedDepth J (decode v) ∧ blockSize n*q ≤ maxLevel (decode v)
    then tile (radius i) J S (decode v) else ∅
  have hm : weightedIntegral z i y J S ≤
      ∑' q, ∑' v : Code n q, weightedIntegral z i y J (B q v) := by
    apply le_trans (weighted_union (A := fun q => ⋃ v : Code n q, B q v) ?_ z y J)
    · exact ENNReal.tsum_le_tsum fun q =>
        weighted_union (fun _ h _ _ => mem_iUnion.mp h) _ _ _
    intro x hx hc hs
    obtain ⟨d,hd,hx'⟩ := choose_depth hs J
    obtain ⟨q,v,rfl,hv⟩ := encode d
    refine ⟨q,mem_iUnion.mpr ⟨v,?_⟩⟩
    rw [show B q v = _ from ite_eq_left ⟨hd,hv⟩]
    exact ⟨hx,hc,hx'⟩
  have hn (q) (v : Code n q) :
      weightedIntegral z i y J (B q v) ≤ inverseBound n * C * (2^q)⁻¹ := by
    unfold B
    split
    · rename_i hh
      rw [mul_comm (inverseBound _ * _),← ENNReal.div_eq_inv_mul,ENNReal.le_div_iff_mul_le
        (.inl (by positivity)) (.inl (by finiteness))]
      exact h _ hh.1 _ hh.2
    · simp [weightedIntegral,beltIntegral,beltPoses,strictPart]
  refine hm.trans ?_
  rw [integralFactor,mul_right_comm,blockPrice,← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro q
  refine (ENNReal.tsum_le_tsum (hn q)).trans_eq ?_
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ac_rfl

end RsaFormal.ForceFront.DiskDecision
