import SoftShelteringPoissonRain.Fluctuation.LocalPrice.Mixture

/-! # Dovetailing positive local table prices at integer cutoffs -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Grid

namespace LocalPrice

/-- A lower quadrature for one constant-dimensional Boolean event at a time. -/
def certified (S : Scene) (d : ℝ) (L : ℕ → ℕ → ℕ → ℝ) :=
  ∀ t n, (∀ k, L t n k ≤ price S d t n) ∧ Tendsto (L t n) atTop (nhds (price S d t n))

def check (d : ℝ) (L : ℕ → ℕ → ℕ → ℝ) (m : ℕ) :=
  ∃ t ≤ m, ∃ n ≤ m, ∃ k ≤ m, 0 < t ∧ 44*d^2*t ≤ m ∧
    1 - (1/16:ℝ)^9 < ∑ j ∈ Finset.range n, L t j k

variable {S : Scene} {d ε : ℝ} {L : ℕ → ℕ → ℕ → ℝ} {m : ℕ}

theorem exact (S : Scene) (d) : certified S d (fun t n _ => price S d t n) :=
  fun _ _ => ⟨fun _ => le_rfl,tendsto_const_nhds⟩

theorem accepts (hd : 0 < d) (hl : certified S d L) (h : check d L m) :
    ∃ t : ℕ, 0 < t ∧ start S d t m := by
  obtain ⟨t,ht,n,_,k,_,ht',hm,h⟩ := h
  have h₁ := finite_lower hd (Nat.cast_nonneg t) (fun j => (hl t j).1 k) n
  exact ⟨t,ht',Nat.cast_nonneg _,show (risk S d t).toReal ≤ (1/16:ℝ)^9 by
    linarith only [h,h₁],ht'.trans_le ht,hm⟩

theorem stops (hd : 0 < d) (hr : enclosing S (d/2)) (hl : certified S d L) :
    ∀ᶠ m in atTop, check d L m := by
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    ((risk_limit hd hr).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [ENNReal.toReal_zero] at h
  obtain ⟨t,ht,he⟩ := ((eventually_gt_atTop (0:ℕ)).and (h.eventually
    (gt_mem_nhds (show (0:ℝ) < (1/16:ℝ)^9 by positivity)))).exists
  have hp : (risk S d t).toReal < (1/16:ℝ)^9 := he
  have hm := (complement_sum hd (Nat.cast_nonneg t) S).tendsto_sum_nat
  obtain ⟨n,hn⟩ := (hm.eventually (lt_mem_nhds (sub_lt_sub_left hp 1))).exists
  have hg := tendsto_finsetSum (Finset.range n) (fun j _ => (hl t j).2)
  obtain ⟨k,hk⟩ := (hg.eventually (lt_mem_nhds hn)).exists
  filter_upwards [eventually_ge_atTop t,eventually_ge_atTop n,eventually_ge_atTop k,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (44*d^2*t))]
    with m h₁ h₂ h₃ h₄
  exact ⟨t,h₁,n,h₂,k,h₃,ht,h₄,hk⟩

theorem exterior (hd : 0 < d) (hr : enclosing S (d/2)) (P : Division S (poses 0 d))
    (hl : certified S d L) (he : 0 < ε) :
    let valid := fun m => check d L m ∧ d^2*R m < ε ∧ P.pieces^2*R m/d^2 < ε
    ∃ m, valid m ∧ (∀ i < m, ¬valid i) ∧
      (∃ t : ℕ, 0 < t ∧ start S d t m) ∧
      ∀ T, tail S T d m < ε ∧ Counts.tail S T d m / d^2 < ε := by
  intro valid
  have h₁ := R_limit.const_mul (d^2)
  have h₂ := (R_limit.const_mul (P.pieces^2)).div_const (d^2)
  rw [mul_zero] at h₁
  rw [mul_zero,zero_div] at h₂
  have h : ∃ m, valid m := ((stops hd hr hl).and
    ((h₁.eventually (gt_mem_nhds he)).and (h₂.eventually (gt_mem_nhds he)))).exists
  have hv := Nat.find_spec h
  obtain ⟨t,ht,ha⟩ := accepts hd hl hv.1
  exact ⟨Nat.find h,hv,fun _ => Nat.find_min h,⟨t,ht,ha⟩,fun T =>
    ⟨(eq77 hd hr ha T).2.trans_lt hv.2.1,
      (div_le_div_of_nonneg_right (Counts.all_tail P hd hr ha T) (sq_nonneg d)).trans_lt hv.2.2⟩⟩

end LocalPrice

end RsaFormal.ForceFront.Fluctuation
