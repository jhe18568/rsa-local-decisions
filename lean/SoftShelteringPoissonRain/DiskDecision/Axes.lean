import SoftShelteringPoissonRain.DiskDecision.Bins

/-! # A safe tangential direction for the two nearest contact layers -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {ι : Type} {a b : Point}

theorem turn_len (a) : len (turn a) = len a := by
  rw [← sq_eq_sq₀ (len_nn _) (len_nn _),len_sq,len_sq]
  simp [turn,dot]; ring

theorem turn_dot (a) : dot a (turn a) = 0 := by simp [turn,dot]; ring

theorem turn_away (a b) :
    ∃ e, len e = len a ∧ dot a e = 0 ∧ 0 ≤ dot b e := by
  rcases le_total 0 (dot b (turn a)) with h|h
  · exact ⟨turn a,turn_len _,turn_dot _,h⟩
  · have he (v) : dot v (-turn a) = -dot v (turn a) := by simp [dot]; ring
    refine ⟨-turn a,?_,by rw [he,turn_dot,neg_zero],by rw [he]; linarith⟩
    rw [← neg_one_smul ℝ,len_smul,turn_len]
    norm_num

theorem choose_axes {A B : Finset ι} (hc : A.card ≤ 1) (hd : B.card ≤ 2) (hs : A ⊆ B)
    {v : ι → Point} (hv : ∀ i ∈ B, len (v i) ∈ Icc 1 2) :
    ∃ n e, len n ∈ Icc 1 2 ∧ len e = len n ∧
      (∀ i ∈ A, v i = n) ∧ ∀ i ∈ B, 0 ≤ dot (v i) e := by
  rcases B.eq_empty_or_nonempty with h|hb
  · have he : len ((1,0) : Point) = 1 := by
      rw [← sq_eq_sq₀ (len_nn _) zero_le_one,len_sq]
      norm_num [dot]
    exact ⟨(1,0),(1,0),by rw [he]; constructor <;> norm_num,rfl,
      fun _ hi => (Finset.notMem_empty _ (h ▸ hs hi)).elim,
      fun _ hi => (Finset.notMem_empty _ (h ▸ hi)).elim⟩
  obtain ⟨i,hi,hA⟩ : ∃ i ∈ B, ∀ j ∈ A, j = i := by
    rcases A.eq_empty_or_nonempty with he|⟨j,hj⟩
    · exact ⟨_,hb.choose_spec,by simp [he]⟩
    · exact ⟨j,hs hj,fun k hk => Finset.card_le_one.mp hc k hk j hj⟩
  obtain ⟨k,hk⟩ : ∃ k, ∀ j ∈ B, j = i ∨ j = k := by
    have hh : (B.erase i).card ≤ 1 := by rw [Finset.card_erase_of_mem hi]; omega
    rcases (B.erase i).eq_empty_or_nonempty with he|⟨k,hk⟩
    · exact ⟨i,fun j hj => .inl (by_contra fun hn => Finset.notMem_empty j
        (he ▸ (show j ∈ B.erase i from Finset.mem_erase.mpr ⟨hn,hj⟩)))⟩
    · exact ⟨k,fun j hj => or_iff_not_imp_left.mpr fun hn =>
        Finset.card_le_one.mp hh _ (Finset.mem_erase.mpr ⟨hn,hj⟩) _ hk⟩
  obtain ⟨e,he,h₁,h₂⟩ := turn_away (v i) (v k)
  refine ⟨v i,e,hv _ hi,he,fun j hj => congrArg v (hA j hj),?_⟩
  intro j hj
  rcases hk j hj with h|h
  · rw [h,h₁]
  · rw [h]; exact h₂

variable [LinearOrder ι] [Fintype ι]
  {J : Finset ι} {d : Depth ι} {x : Table ι} {L : ℕ} {j : ι}

theorem rate_axes (hb : balancedDepth J d) (hm : Matches J d x) (hL : maxLevel d = L)
    (hj : j ∈ J) :
    ∃ n e, len n ∈ Icc 1 2 ∧ len e = len n ∧
      (∀ i, axisDepth d L j 2 < d (i,j) → x j-x i = n) ∧
      ∀ i, axisDepth d L j 3 < d (i,j) → 0 ≤ dot (x j-x i) e := by
  let A := incoming (layer d (axisDepth d L j 2)) j
  let B := incoming (layer d (axisDepth d L j 3)) j
  have h₁ (i) : i ∈ A ↔ axisDepth d L j 2 < d (i,j) := by simp [A,layer]
  have h₂ (i) : i ∈ B ↔ axisDepth d L j 3 < d (i,j) := by simp [B,layer]
  have hs : A ⊆ B := fun i hi => (h₂ i).mpr
    ((depth_anti d L j (by decide : 2 ≤ 3)).trans_lt ((h₁ i).mp hi))
  have hv (i) (hi : i ∈ B) : len (x j-x i) ∈ Icc 1 2 := by
    have hd := Nat.zero_lt_of_lt ((h₂ i).mp hi)
    obtain ⟨hl,hu⟩ := hm j hj i (hb i j hd).1
    rw [len_sub,euclid_sym]
    exact ⟨by linarith [scale_pos (d (i,j)+1)],by linarith [hu hd,scale_le (d (i,j))]⟩
  obtain ⟨n,e,hn,he,h₃,h₄⟩ := choose_axes (v := fun i => x j-x i)
    (Nat.le_of_lt_succ (depth_card hL j (by decide : 0 < 2)))
    (Nat.le_of_lt_succ (depth_card hL j (by decide : 0 < 3))) hs hv
  exact ⟨n,e,hn,he,fun i hi => h₃ i ((h₁ i).mpr hi),fun i hi => h₄ i ((h₂ i).mpr hi)⟩

end RsaFormal.ForceFront.DiskDecision
