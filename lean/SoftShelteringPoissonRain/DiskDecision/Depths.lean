import SoftShelteringPoissonRain.DiskDecision.Generic

/-! # Charging second and third predecessor gaps by nested degrees -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {ι : Type} [Fintype ι] [LinearOrder ι]
  {J : Finset ι} {x : Table ι} {d : Depth ι} {L : ℕ}

def balancedDepth (J : Finset ι) (d : Depth ι) :=
  ∀ i j, 0 < d (i,j) → i < j ∧ j ∈ J

def maxLevel (d : Depth ι) := Finset.univ.sup d

def axisDepth (d : Depth ι) (L : ℕ) (j : ι) (b : ℕ) :=
  ∑ k ∈ Finset.range L, if b ≤ (incoming (layer d k) j).card then 1 else 0

def clockCost (d : Depth ι) (L : ℕ) (j : ι) :=
  axisDepth d L j 2 + axisDepth d L j 3

def levelAt (d : Depth ι) (L : ℕ) (j : ι) := axisDepth d L j 1

omit [LinearOrder ι] in
theorem max_bound (d : Depth ι) (e) : d e ≤ maxLevel d :=
  Finset.le_sup (f := d) (Finset.mem_univ e)

omit [LinearOrder ι] in
theorem high_nonempty (d : Depth ι) (L) (h : maxLevel d = L) {k} (hk : k < L) :
    (layer d k).Nonempty := by
  by_contra! hn
  have hh : maxLevel d ≤ k := by
    apply Finset.sup_le
    intro e _
    exact le_of_not_gt fun h₀ => Finset.notMem_empty e (hn ▸ (show e ∈ layer d k from
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₀⟩))
  omega

theorem depth_le (d : Depth ι) (L j b) : axisDepth d L j b ≤ L := by
  unfold axisDepth
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le

theorem depth_anti (d : Depth ι) (L j) {a b} (hab : a ≤ b) :
    axisDepth d L j b ≤ axisDepth d L j a := by
  apply Finset.sum_le_sum
  intro k _
  split_ifs <;> omega

theorem depth_card (h : maxLevel d = L) (j : ι) {b : ℕ} (hb : 0 < b) :
    (incoming (layer d (axisDepth d L j b)) j).card < b := by
  let l := axisDepth d L j b
  by_contra! hn
  have hl : l < L := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (hb.trans_le hn)
    exact (Finset.mem_filter.mp (mem_incoming.mp hi)).2.trans_le ((max_bound _ _).trans_eq h)
  have he : Finset.range (l+1) ⊆ (Finset.range L).filter
      (fun k => b ≤ (incoming (layer d k) j).card) := by
    intro k hk
    have h₁ := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (h₁.trans_lt hl),
      hn.trans (Finset.card_le_card ?_)⟩
    intro i hi
    exact mem_incoming.mpr (layer_anti d h₁ (mem_incoming.mp hi))
  have ht : l+1 ≤ l := by
    have hu := Finset.card_le_card he
    rw [Finset.card_range] at hu
    refine hu.trans_eq ?_
    unfold l axisDepth
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  omega

theorem level_dominates (h : maxLevel d = L) (i j) : d (i,j) ≤ levelAt d L j := by
  by_contra! hn
  have he := depth_card h j (by decide : 0 < 1)
  have hi : i ∈ incoming (layer d (levelAt d L j)) j :=
    mem_incoming.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
  exact (Nat.not_lt_of_le (show 1 ≤ (incoming (layer d (levelAt d L j)) j).card from
    Finset.card_pos.mpr ⟨i,hi⟩)) he

theorem cost_split (d : Depth ι) (L) :
    demand weight d L = ∑ j, clockCost d L j := by
  have he (n) : fee n = (if 2 ≤ n then 1 else 0) + (if 3 ≤ n then 1 else 0) := by
    unfold fee; split_ifs <;> omega
  simp only [demand,weight_all,he,clockCost,axisDepth,Finset.sum_add_distrib]
  rw [Finset.sum_comm,Finset.sum_comm (s := Finset.range L)]

theorem standard_bill (h : maxLevel d = L) :
    demand standard d L = demand weight d L + L := by
  simp only [demand,standard,Finset.sum_add_distrib]
  congr 1
  simpa using Finset.sum_congr (s₁ := Finset.range L) rfl
    (fun k hk => bonus_pos (high_nonempty d L h (Finset.mem_range.mp hk)))

theorem bonus_bill (h : maxLevel d = L) : demand bonus d L = L := by
  have he := standard_bill h
  simp only [demand,standard,Finset.sum_add_distrib,add_right_inj] at he
  exact he

theorem specific_bill (d : Depth ι) (L) (y : ι) :
    demand (specific y) d L = demand weight d L + levelAt d L y := by
  simp only [demand,specific,head_iff,← Finset.card_pos,levelAt,axisDepth,
    Finset.sum_add_distrib,Nat.lt_iff_add_one_le]

end RsaFormal.ForceFront.DiskDecision
