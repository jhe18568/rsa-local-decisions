import SoftShelteringPoissonRain.DiskDecision.Depths

/-! # Selecting bins by actual strictly positive gaps and checking their energy widths -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

open scoped Topology
variable {ι : Type} [LinearOrder ι] [Fintype ι]
  {J : Finset ι} {d : Depth ι} {x : Table ι} {R : ℝ}

def Matches (J : Finset ι) (d : Depth ι) (x : Table ι) :=
  ∀ j ∈ J, ∀ i < j, 1+scale (d (i,j)+1) ≤ euclid (x i) (x j) ∧
    (0 < d (i,j) → euclid (x i) (x j) ≤ 1+scale (d (i,j)))

def widthFactor (R : ℝ) := 2*R^2 + 2

theorem widthFactor_pos (R : ℝ) : 0 < widthFactor R := by unfold widthFactor; positivity

theorem scale_le (n) : scale n ≤ 1 := (scale_anti (Nat.zero_le n)).trans_eq (by simp [scale])

theorem scale_step (n) : scale (n+1) = scale n / 16 := by rw [scale,scale,pow_succ]; ring

theorem gap_bin {d : ℝ} (h : 1 < d) :
    ∃ k, 1+scale (k+1) ≤ d ∧ (0 < k → d ≤ 1+scale k) := by
  obtain ⟨k,hk⟩ := (scale_zero.eventually (gt_mem_nhds (sub_pos.mpr h))).exists
  have he : ∃ j, 1 + scale (j+1) ≤ d :=
    ⟨k,by linarith [(scale_anti k.le_succ).trans hk.le]⟩
  refine ⟨Nat.find he,Nat.find_spec he,?_⟩
  intro hn
  have hl := Nat.find_min he (Nat.sub_lt hn (by decide : 0 < 1))
  rw [Nat.sub_add_cancel hn] at hl
  exact (lt_of_not_ge hl).le

omit [Fintype ι] in
theorem choose_depth (hx : separatedTable x) (J : Finset ι) :
    ∃ d, balancedDepth J d ∧ Matches J d x := by
  have he (i j) : ∃ k : ℕ, (0 < k → i < j ∧ j ∈ J) ∧
      (i < j → j ∈ J → 1+scale (k+1) ≤ euclid (x i) (x j) ∧
        (0 < k → euclid (x i) (x j) ≤ 1+scale k)) := by
    by_cases h : i < j ∧ j ∈ J
    · obtain ⟨k,hh⟩ := gap_bin (hx _ _ h.1.ne)
      exact ⟨k,fun _ => h,fun _ _ => hh⟩
    · exact ⟨0,by simp,fun hl hm => (h ⟨hl,hm⟩).elim⟩
  choose d hd using he
  exact ⟨Function.uncurry d,fun i j => (hd i j).1,fun j hj i hi => (hd i j).2 hi hj⟩

omit [Fintype ι] in
theorem balancedDepth.causal (h : balancedDepth J d) : causalDepth d :=
  fun _ he => (h _ _ he).1

omit [Fintype ι] in
theorem fits_bands (hs : x ∈ configs R) (hb : balancedDepth J d) (hm : Matches J d x) :
    bands d (widthFactor R) x := by
  rintro ⟨i,j⟩
  rw [contactScore,energy_sq]
  change |euclid (x i) (x j)^2/2-1/2| ≤ widthFactor R * scale (d (i,j))
  unfold widthFactor
  rcases Nat.eq_zero_or_pos (d (i,j)) with he|he
  · rw [he,scale,pow_zero,mul_one]
    have hd : euclid (x i) (x j) ≤ 2*R := by
      have hh := euclid_tri (x i) 0 (x j)
      rw [euclid_sym 0] at hh
      linarith [hs i,hs j]
    rw [abs_le]
    constructor <;> nlinarith [euclid_nn (x i) (x j)]
  · obtain ⟨hi,hj⟩ := hb i j he
    obtain ⟨hl,hu⟩ := hm j hj i hi
    have hn := scale_pos (d (i,j))
    rw [abs_of_nonneg (by nlinarith [scale_pos (d (i,j)+1)])]
    nlinarith [scale_le (d (i,j)),pow_le_pow_left₀ (euclid_nn _ _) (hu he) 2,mul_nonneg (sq_nonneg R) hn.le]

theorem depth_zero_outside (hb : balancedDepth J d) {j} (hj : j ∉ J) (L) :
    clockCost d L j = 0 := by
  have hem (k) : incoming (layer d k) j = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hv := (Finset.mem_filter.mp (mem_incoming.mp hi)).2
    exact hj (hb i j (Nat.zero_lt_of_lt hv)).2
  simp [clockCost,axisDepth,hem]

end RsaFormal.ForceFront.DiskDecision
