import SoftShelteringPoissonRain.DiskDecision.Boxes

/-! # Base-sixteen contact layers and their total cost -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

open scoped Topology

def scale (n : ℕ) := (1/16:ℝ)^n

theorem scale_pos (n) : 0 < scale n := by unfold scale; positivity

theorem scale_anti : Antitone scale :=
  fun _ _ h => pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num) h

theorem scale_zero : Tendsto scale atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem scale_cancel (n) : ENNReal.ofReal (scale n) * (16:ℝ≥0∞)^n = 1 := by
  rw [← ENNReal.ofReal_ofNat (n := 16),← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 16),
    ← ENNReal.ofReal_mul (scale_pos _).le,scale,← mul_pow]
  norm_num

variable {β : Type} [Fintype β]

def demand (need : Finset β → ℕ) (d : β → ℕ) (L : ℕ) :=
  ∑ k ∈ Finset.range L, need (layer d k)

def capNeed (need : Finset β → ℕ) := ∑ E, need E

theorem pay_after {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {α : Type} [Fintype α] {f : α → V} {g : β → V} (d : β → ℕ) (L K : ℕ)
    (need : Finset β → ℕ) (he : enoughRows f g ∅)
    (h : ∀ k, K ≤ k → Fintype.card α + need (layer d k) ≤
      rowRank (combined f g (layer d k))) :
    ∃ B : Finset β, enoughRows f g B ∧
      demand need d L ≤ K * capNeed need + ∑ e ∈ B, d e := by
  let due k := if K ≤ k then need (layer d k) else 0
  have hl (k) (_ : k < L) : Fintype.card α + due k ≤ rowRank (combined f g (layer d k)) := by
    unfold due
    split
    · exact h _ ‹_›
    · have hs : combined f g ∅ ⊆ combined f g (layer d k) :=
        union_subset_union Subset.rfl (image_mono (Finset.empty_subset _))
      simpa only [Finset.card_empty] using (le_trans he (rank_mono hs))
  obtain ⟨B,hb,hc⟩ := pay_layers d L due he hl
  refine ⟨B,hb,?_⟩
  let early k := if k < K then capNeed need else 0
  have he' (k) : need (layer d k) ≤ early k + due k := by
    have ha : need (layer d k) ≤ capNeed need :=
      Finset.single_le_sum (f := need) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    unfold early due
    split_ifs <;> omega
  have ha : (∑ k ∈ Finset.range L, early k) ≤ K * capNeed need := by
    unfold early
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
    apply Nat.mul_le_mul_right
    exact le_trans (Finset.card_le_card (t := Finset.range K) (fun _ h =>
      Finset.mem_range.mpr (Finset.mem_filter.mp h).2)) (Finset.card_range _).le
  unfold demand
  refine le_trans (Finset.sum_le_sum (fun k _ => he' k)) ?_
  rw [Finset.sum_add_distrib]
  exact Nat.add_le_add ha hc

theorem absorb_widths (D : ℝ) (B : Finset β) (d : β → ℕ) {n m : ℕ}
    (h : n ≤ m + ∑ e ∈ B, d e) :
    (∏ e ∈ B, ENNReal.ofReal (D*scale (d e))) * 16^n ≤
      (1+ENNReal.ofReal D)^Fintype.card β * 16^m := by
  have hf (e) : ENNReal.ofReal (D*scale (d e)) * (16:ℝ≥0∞)^(d e) ≤ 1 + ENNReal.ofReal D := by
    rw [ENNReal.ofReal_mul' (scale_pos _).le,mul_assoc,scale_cancel,mul_one]
    exact le_add_self
  have hu : (∏ e ∈ B, ENNReal.ofReal (D*scale (d e))) *
      16^(∑ e ∈ B, d e) ≤ (1+ENNReal.ofReal D)^Fintype.card β := by
    rw [← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
    refine (Finset.prod_le_prod (fun e _ => hf e)).trans ?_
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ le_self_add (Finset.card_le_univ _)
  refine (mul_le_mul_right (pow_le_pow_right₀ (by norm_num : (1:ℝ≥0∞) ≤ 16) h) _).trans ?_
  rw [add_comm m,pow_add,← mul_assoc]
  exact mul_le_mul_left hu _

end RsaFormal.ForceFront.DiskDecision
