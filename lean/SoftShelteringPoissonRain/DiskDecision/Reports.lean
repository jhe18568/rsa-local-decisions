import SoftShelteringPoissonRain.DiskDecision.RingCost

/-! # Time-uniform and late-event bounds obtained by summing the actual arrival bins -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {I : Finset ℕ} {C M : ℝ≥0∞} {a : ℝ} {F : Query}

def possibleReport (F : Query) (z : Point) (X : Sky) :=
  ∃ p, Mention F z X p

def laterReport (F : Query) (z : Point) (t : ℝ) (X : Sky) :=
  ∃ p, Mention F z X p ∧ t < p.2

theorem epoch_mono : Monotone epoch := by
  intro a b h
  rw [epoch_power,epoch_power]
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 16 h)

theorem assigned_bin (t : ℝ) (ht : 0 ≤ t) : ∃ m, epoch m ≤ 1+t ∧ t < epoch (m+1) := by
  have he : ∃ m, t < epoch (m+1) := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt t (by norm_num : (1:ℝ) < 2)
    exact ⟨k,by rw [epoch_power]; exact hk.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))⟩
  refine ⟨Nat.find he,?_,Nat.find_spec he⟩
  rcases Nat.eq_zero_or_pos (Nat.find he) with h|h
  · rw [h,epoch_power,mul_zero,pow_zero]
    linarith
  · have hh := Nat.find_min he (Nat.sub_lt h (by decide : 0 < 1))
    rw [Nat.sub_add_cancel h] at hh
    linarith

theorem bins_union {B : ℕ → Set Sample} (k : ℕ)
    (h : ∀ m, storm (B m) * 2^m ≤ C) :
    storm (⋃ i : ℕ, B (k+i)) * 2^k ≤ C*2 := by
  refine (mul_le_mul_left (measure_iUnion_le _) _).trans ?_
  rw [← ENNReal.tsum_mul_right,← ENNReal.tsum_geometric_two,← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  rw [← ENNReal.inv_pow,mul_comm C,← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by finiteness)),
    ENNReal.tsum_geometric_two,mul_assoc,← pow_add]
  exact h _

theorem Mention.time {X : Sky} {z : Point} {p : Atom}
    (hr : RegularRain (arena z) plane (X ∩ space plane)) (h : Mention F z X p) : 0 < p.2 :=
  (hr.2.2 h.win.1).2

theorem Plan.global (hp : Plan I) (ha : RiskBound a C)
    (hf : ∀ i ∈ insert 0 I, TestAt i F M) (z : Point) :
    storm {ω | possibleReport F z (raw ω)} ≤ factor I C * M * 2 := by
  have hs : {ω | possibleReport F z (raw ω)} ≤ᵐ[storm]
      ⋃ m : ℕ, {ω | reported F z (0+m) (raw ω)} := by
    filter_upwards [plane_regular z] with ω hr
    rintro ⟨p,h⟩
    obtain ⟨m,h₁,h₂⟩ := assigned_bin p.2 (h.time hr).le
    exact mem_iUnion.mpr ⟨m,by rw [zero_add]; exact ⟨p,h,h₁,h₂.le⟩⟩
  have he := bins_union (B := fun m => {ω | reported F z m (raw ω)}) 0 (hp.report_bound ha hf z)
  rw [pow_zero,mul_one] at he
  exact (measure_mono_ae hs).trans he

theorem Plan.late (hp : Plan I) (ha : RiskBound a C)
    (hf : ∀ i ∈ insert 0 I, TestAt i F M) (z : Point) (k : ℕ) :
    storm {ω | laterReport F z (epoch k) (raw ω)} * 2^k ≤ factor I C * M * 2 := by
  have hs : {ω | laterReport F z (epoch k) (raw ω)} ≤ᵐ[storm]
      ⋃ i : ℕ, {ω | reported F z (k+i) (raw ω)} := by
    filter_upwards [plane_regular z] with ω hr
    rintro ⟨p,h,ht⟩
    obtain ⟨m,h₁,h₂⟩ := assigned_bin p.2 (h.time hr).le
    have hm : k ≤ m := le_of_not_gt fun h => (ht.trans h₂).not_ge (epoch_mono h)
    exact mem_iUnion.mpr ⟨m-k,by rw [Nat.add_sub_of_le hm]; exact ⟨p,h,h₁,h₂.le⟩⟩
  exact (mul_le_mul_left (measure_mono_ae hs) _).trans
    (bins_union (B := fun m => {ω | reported F z m (raw ω)}) k (hp.report_bound ha hf z))

end RsaFormal.ForceFront.DiskDecision
