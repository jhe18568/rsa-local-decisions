import SoftShelteringPoissonRain.Fluctuation.Certificates.Payments

/-! # A finite stopping test if the explicitly derived local integrals have certified upper sums -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Grid

variable {S : Scene} {d t ε : ℝ}

def thresholdValue : ℝ≥0∞ := ENNReal.ofReal ((1/16:ℝ)^9)

/-- Only a fixed-integral quadrature property. There is no uniform
accuracy requirement in t, the position prefix or the geometry. -/
def upperSums (S : Scene) (d : ℝ) (U : ℕ → ℕ → ℝ≥0∞) :=
  ∀ i : ℕ, (∀ k, budget S d i ≤ U i k) ∧ Tendsto (U i) atTop (nhds (budget S d i))

def stopsAt (U : ℕ → ℕ → ℝ≥0∞) (d a ε : ℝ) (m : ℕ) :=
  1 ≤ m ∧ d^2*R m < ε ∧ a^2*R m/d^2 < ε ∧
    ∃ i ≤ m, ∃ k ≤ m, 0 < i ∧ 44*d^2*i ≤ m ∧ U i k < thresholdValue

theorem exact_upper (S : Scene) (d : ℝ) : upperSums S d (fun i _ => budget S d i) :=
  fun _ => ⟨fun _ => le_rfl,tendsto_const_nhds⟩

theorem eventually_stops {U} (hu : upperSums S d U) (he : 0 < ε) (a : ℝ) :
    ∀ᶠ m in atTop, stopsAt U d a ε m := by
  have h := (budget_limit S d).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hp : 0 < thresholdValue := by unfold thresholdValue; positivity
  obtain ⟨i,hi,h'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (h.eventually (gt_mem_nhds hp))).exists
  obtain ⟨k,hk⟩ := ((hu i).2.eventually (gt_mem_nhds h')).exists
  have h₁ := R_limit.const_mul (d^2)
  have h₂ := (R_limit.const_mul (a^2)).div_const (d^2)
  rw [mul_zero] at h₁
  rw [mul_zero,zero_div] at h₂
  filter_upwards [eventually_ge_atTop i,eventually_ge_atTop k,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (44*d^2*i)),
    h₁.eventually (gt_mem_nhds he),h₂.eventually (gt_mem_nhds he)]
    with m h₃ h₄ h₅ h₆ h₇
  exact ⟨hi.trans_le h₃,h₆,h₇,i,h₃,k,h₄,hi,h₅,hk⟩

theorem certified_exterior (hd : 0 < d) (hr : enclosing S (d/2))
    (P : Division S (poses 0 d)) {U} (hu : upperSums S d U) (he : 0 < ε) :
    ∃ m, stopsAt U d P.pieces ε m ∧ (∀ j < m, ¬stopsAt U d P.pieces ε j) ∧
      ∀ T, tail S T d m < ε ∧ Counts.tail S T d m / d^2 < ε := by
  have h := (eventually_stops hu he P.pieces).exists
  refine ⟨Nat.find h,Nat.find_spec h,fun _ => Nat.find_min h,fun T => ?_⟩
  obtain ⟨h₁,h₂,h₃,i,_,k,_,_,hm,hk⟩ := Nat.find_spec h
  have ha : start S d i (Nat.find h) :=
    ⟨Nat.cast_nonneg _,budget_small hd hr (Nat.cast_nonneg _) (((hu i).1 k).trans hk.le),h₁,hm⟩
  exact ⟨(eq77 hd hr ha T).2.trans_lt h₂,
    (div_le_div_of_nonneg_right (Counts.all_tail P hd hr ha T) (sq_nonneg d)).trans_lt h₃⟩

end RsaFormal.ForceFront.Fluctuation
