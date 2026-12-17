import SoftShelteringPoissonRain.Fluctuation.Counts.Rate

/-! # Discrete summation on complete square shells, including the first separated layer -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Grid

namespace Counts

def block (m : ℕ) := Grid.sites (4*m)

def layer (j : ℕ) := block (j+1) \ block j

def outer (m : ℕ) (f : Site → ℝ) (i : Site) := if 4*m < rad i then f i else 0

theorem block_card (m) : (block m).card = (8*m+1)^2 := by
  rw [block,sites_card]; congr 2; ring

@[simp] theorem mem_block {i : Site} {m} : i ∈ block m ↔ rad i ≤ 4*m := mem_sites

theorem monotone : Monotone block := by
  intro m n h i hi
  rw [mem_block] at hi ⊢; omega

theorem exhaust (s : Finset Site) (m : ℕ) : ∃ k, s ⊆ block (k+m) :=
  ⟨s.sup rad,fun i hi => mem_block.mpr
    ((Finset.le_sup (f := rad) hi).trans (by omega))⟩

variable {m : ℕ} {rate : ℕ → ℝ} {f : Site → ℝ} {b a : ℝ}

theorem shell_sum (h : ∀ i, 0 ≤ f i) (hm : ∀ i ∈ block m, f i = 0)
    (hn : ∀ i, 0 ≤ rate i)
    (hs : HasSum (fun i : ℕ => shellFactor (i+m)*rate (i+m)) a)
    (hf : ∀ j ≥ m, ∀ i : Site, 4*j < rad i → f i ≤ rate j)
    (s : Finset Site) : ∑ i ∈ s, f i ≤ a := by
  have h₁ (k) : (∑ i ∈ layer (k+m), f i) ≤ shellFactor (k+m)*rate (k+m) := by
    refine le_trans (Finset.sum_le_sum (g := fun _ => rate (k+m)) ?_) ?_
    · intro i hi
      exact hf _ (by omega) i (lt_of_not_ge fun he =>
        (Finset.mem_sdiff.mp hi).2 (mem_block.mpr he))
    · rw [Finset.sum_const,nsmul_eq_mul,layer,block,block,grid_increment]
      exact mul_le_mul_of_nonneg_right (by unfold shellFactor; linarith) (hn _)
  have h₂ (k) : (∑ i ∈ block (k+m), f i) ≤
      ∑ i ∈ Finset.range k, shellFactor (i+m)*rate (i+m) := by
    induction k with
    | zero =>
      rw [Nat.zero_add,Finset.sum_eq_zero hm,Finset.range_zero,Finset.sum_empty]
    | succ k ih =>
      have he : block (k+1+m) = block (k+m) ∪ layer (k+m) := by
        rw [Nat.succ_add,layer,Finset.union_sdiff_of_subset (monotone (Nat.le_succ _))]
      rw [he,Finset.sum_union (show Disjoint (block (k+m)) (layer (k+m)) from
        Finset.disjoint_left.mpr fun _ hi he => (Finset.mem_sdiff.mp he).2 hi),Finset.sum_range_succ]
      exact add_le_add ih (h₁ _)
  obtain ⟨k,hk⟩ := exhaust s m
  exact (Finset.sum_le_sum_of_subset_of_nonneg hk (fun _ _ _ => h _)).trans ((h₂ k).trans
    (sum_le_hasSum _ (fun _ _ => mul_nonneg (by unfold shellFactor; positivity) (hn _)) hs))

theorem count_tail (hb : 0 ≤ b) (hn : ∀ i, 0 ≤ rate i)
    (hs : HasSum (fun i : ℕ => shellFactor (i+m)*rate (i+m)) a)
    (hf : ∀ j ≥ m, ∀ i : Site, 4*j < rad i → |f i| ≤ b*rate j) :
    Summable (fun i => |f i|) ∧ (∑' i, outer m (fun i => |f i|) i) ≤ b*a := by
  let g := outer m (fun i => |f i|)
  have he := (hs.mul_left b)
  have he' : HasSum (fun i : ℕ => shellFactor (i+m)*(b*rate (i+m))) (b*a) :=
    he.congr_fun (fun _ => by ring)
  have hg (i) : 0 ≤ g i := by unfold g outer; split; exact abs_nonneg _; exact le_rfl
  have hu (s : Finset Site) : ∑ i ∈ s, g i ≤ b*a := by
    refine shell_sum hg (fun i hi => ?_) (fun i => mul_nonneg hb (hn i)) he' ?_ s
    · exact ite_eq_right (mem_block.mp hi).not_gt
    · intro j hj i hi
      have ha : 4*m < rad i := by omega
      simpa only [g,outer,ha,ite_true] using hf j hj i hi
  have hg' := summable_of_sum_le hg hu
  have hc : Summable (fun i => |f i| - g i) := by
    refine summable_of_ne_finset_zero (s := block m) ?_
    intro i hi
    have h' : 4*m < rad i := lt_of_not_ge (mt mem_block.mpr hi)
    simp [g,outer,h']
  exact ⟨by simpa using hc.add hg',hg'.tsum_le_of_sum_le hu⟩

end Counts

end RsaFormal.ForceFront.Fluctuation
