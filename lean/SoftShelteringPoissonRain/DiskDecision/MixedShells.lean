import SoftShelteringPoissonRain.DiskDecision.DistanceSum

/-! # Summing unweighted mixed-width counts on both sides of the square-root separation -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {h δ u : ℝ}

theorem around_sum {f : ℕ → ℝ≥0∞} {C : ℝ} (hc : 0 ≤ C) (k : ℕ)
    (h₁ : ∀ i < k, f (k-1-i) ≤ ENNReal.ofReal (C/2^i))
    (h₂ : ∀ i, f (k+i) ≤ ENNReal.ofReal (C/2^i)) :
    ∑' j, f j ≤ ENNReal.ofReal (4*C) := by
  have hh : (∑ i ∈ Finset.range k, f i) ≤ ENNReal.ofReal (2*C) := by
    rw [← Finset.sum_range_reflect]
    have hb : (∑' i : ℕ, ENNReal.ofReal (C/2^i)) ≤ ENNReal.ofReal (2*C) :=
      halves_sum (fun _ => le_rfl)
    exact (Finset.sum_le_sum (fun _ hi => h₁ _ (Finset.mem_range.mp hi))).trans
      ((ENNReal.sum_le_tsum (Finset.range k)).trans hb)
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro n
  refine (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left n k))).trans ?_
  rw [Finset.sum_range_add]
  refine (add_le_add hh ((ENNReal.sum_le_tsum (Finset.range n)).trans
    (halves_sum h₂))).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

theorem root_bin (hd : 0 < δ) (hh : 0 < h) :
    ∃ k : ℕ, √(dyad δ k) ≤ 2 * √(√h) ∧ (k ≠ 0 → √(√h) ≤ √(dyad δ k)) := by
  rcases le_total δ (√h) with hs|hs
  · refine ⟨0,?_,by simp⟩
    simp only [dyad,pow_zero,div_one]
    linarith [sqrt_le_sqrt hs,sqrt_nonneg (√h)]
  obtain ⟨k,hl,hu⟩ := separation_bin (sqrt_pos.mpr hh) hs
  refine ⟨k,?_,fun _ => sqrt_le_sqrt hu⟩
  rw [← sq_le_sq₀ (by positivity) (by positivity),sq_sqrt (dyad_pos hd k).1.le,
    mul_pow,sq_sqrt (sqrt_nonneg h)]
  linarith

theorem dyad_shift (hd : 0 < δ) (k i : ℕ) :
    √(dyad δ (k+i)) * 2^i = √(dyad δ k) := by
  apply mul_right_cancel₀ (by positivity : (2:ℝ)^k ≠ 0)
  rw [mul_assoc,← pow_add,add_comm i,dyad_sum hd,dyad_sum hd]

theorem min_root (hh : 0 < h) (hu : 0 < u) : min u (h/u) ≤ √h := by
  rcases le_total u (√h) with hl|hl
  · exact min_le_of_left_le hl
  · exact min_le_of_right_le ((div_le_iff₀ hu).mpr (by
      nlinarith [sq_sqrt hh.le,sqrt_nonneg h]))

theorem shell_after (hd : 0 < δ) (hh : 0 < h) {k : ℕ}
    (hk : √(dyad δ k) ≤ 2 * √(√h)) (i : ℕ) :
    min (dyad δ (k+i)) (h/dyad δ (k+i)) * √(dyad δ (k+i)) ≤
      2*√h*√(√h)/2^i := by
  rw [le_div_iff₀ (by positivity),mul_assoc,dyad_shift hd]
  refine (mul_le_mul (min_root hh (dyad_pos hd _).1) hk (sqrt_nonneg _)
    (sqrt_nonneg _)).trans_eq ?_
  ring

theorem shell_before (hd : 0 < δ) (hh : 0 < h) {k : ℕ}
    (hk : √(√h) ≤ √(dyad δ k)) {i : ℕ} (hi : i < k) :
    min (dyad δ (k-1-i)) (h/dyad δ (k-1-i)) * √(dyad δ (k-1-i)) ≤
      2*√h*√(√h)/2^i := by
  let j := k-1-i
  have he : k = j+(i+1) := by unfold j; omega
  have ha : √(√h) * 2^i ≤ √(dyad δ j) := by
    refine (mul_le_mul hk (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (Nat.le_succ i)) (by positivity) (sqrt_nonneg _)).trans_eq ?_
    exact (congrArg (fun l => √(dyad δ l)*2^(i+1)) he).trans (dyad_shift hd j (i+1))
  have hj := (dyad_pos hd j).1
  have he' : h/dyad δ j * √(dyad δ j) = h/√(dyad δ j) := by
    field_simp
    rw [sq_sqrt hj.le]
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (sqrt_nonneg _)).trans ?_
  change h/dyad δ j * √(dyad δ j) ≤ _
  rw [he',div_le_div_iff₀ (by positivity) (by positivity)]
  have hm := mul_le_mul_of_nonneg_left ha (show 0 ≤ 2*√h*√(√h) by positivity)
  calc
    h*2^i ≤ 2*h*2^i := by linarith only [show 0 ≤ h*2^i by positivity]
    _ = 2*√h*√(√h)*(√(√h)*2^i) := by
      rw [← mul_assoc,mul_assoc (2*√h),mul_self_sqrt (sqrt_nonneg _),
        mul_assoc 2 (√h),mul_self_sqrt hh.le]
    _ ≤ _ := hm

theorem three_quarters (hh : 0 < h) : √h*√(√h) = h^((3:ℝ)/4) := by
  simp only [sqrt_eq_rpow,← Real.rpow_mul hh.le,← Real.rpow_add hh]
  norm_num

/-- Summation about the transition u = √h, with no distance weight. -/
theorem mixed_count :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ z s v h, v ∈ Icc 0 h → h ∈ Ioc 0 ε →
      pairSum z s v h univ (fun _ => 1) ≤ ENNReal.ofReal (C*v*h^((3:ℝ)/4)) := by
  obtain ⟨δ,C,hd,hC,hc⟩ := close_counts
  obtain ⟨ε,B,he,hB,hf⟩ := far_counts hd
  refine ⟨min 1 (min δ ε),B+8*C,by positivity,by positivity,fun z s v h hv hh => ?_⟩
  have hv' := hv.1
  have hh' := hh.1
  obtain ⟨h₀,h₁⟩ := le_min_iff.mp hh.2
  obtain ⟨ha,hb⟩ := le_min_iff.mp h₁
  let f := fun j => pairSum z s v h (shellAt δ j) (fun _ => 1)
  have hp (j i : ℕ) (ht : min (dyad δ j) (h/dyad δ j)*√(dyad δ j) ≤
        2*√h*√(√h)/2^i) :
      f j ≤ ENNReal.ofReal (2*C*v*h^((3:ℝ)/4)/2^i) := by
    refine (hc z s v h _ hv ha (dyad_pos hd j)).1.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← three_quarters hh']
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left ht
      (show 0 ≤ C*v by positivity)).trans_eq ?_)
    · exact (mul_assoc _ _ _).le
    · ring
  obtain ⟨k,hk,hk'⟩ := root_bin hd hh'
  have hs := around_sum (f := f) (show 0 ≤ 2*C*v*h^((3:ℝ)/4) by positivity) k
    (fun i hi => hp _ _ (shell_before hd hh' (hk' (by omega)) hi))
    (fun i => hp _ _ (shell_after hd hh' hk i))
  have hu : h ≤ h^((3:ℝ)/4) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hh' h₀ (by norm_num : (3:ℝ)/4 ≤ 1)
  refine (pairSum_split z s v h δ measurable_const).trans
    ((add_le_add (hf z s v h hv hb).1 hs).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by
    linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ B*v by positivity)])

end RsaFormal.ForceFront.DiskDecision
