import SoftShelteringPoissonRain.DiskDecision.Laplace

/-! # Two uniform upper bounds for the wall-free disk process and their matching lower bounds -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


local notation "P" => Measure.real (law plane)

/-- The two upper bounds, valid at every positive deterministic time. -/
theorem disk_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ z T, 0 < T →
      P (pending z T) ≤ C/T ∧
      deficit z T ≤ P (liveAt z T) ∧ P (liveAt z T) ≤ C/√T := by
  obtain ⟨K,hK,h⟩ := uniform_tail true
  obtain ⟨L,hL,g⟩ := uniform_tail false
  refine ⟨K+L,add_pos hK hL,fun z T ht => ?_⟩
  have hu := h z T ht
  rw [tail_true,show degree true = 2 from rfl,sq_sqrt ht.le] at hu
  have hv := g z T ht
  rw [tail_false,show degree false = 1 from rfl,pow_one] at hv
  exact ⟨hu.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hL.le) ht.le),
    sub_nonneg.mp ((residuals z ht.le).2.symm ▸ measureReal_nonneg),
    hv.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left hK.le) (sqrt_nonneg _))⟩

/-- Both undecided outcomes have the inverse-time order separately. -/
theorem residual_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z T, 1 ≤ T →
      deficit z T - P (promised z T) ∈ Icc (c/T) (C/T) ∧
      P (liveAt z T) - deficit z T ∈ Icc (c/T) (C/T) ∧
      P (pending z T ∩ finalHit z) ∈ Icc (c/T) (C/T) ∧
      P (pending z T \ finalHit z) ∈ Icc (c/T) (C/T) := by
  obtain ⟨C,hC,h⟩ := disk_upper
  refine ⟨residualFloor,C,residualFloor_pos,hC,fun z T ht => ?_⟩
  have hT := zero_lt_one.trans_le ht
  obtain ⟨h₁,h₂,_⟩ := two_remainders z ht
  rw [← (residuals z hT.le).1,← (residuals z hT.le).2]
  have hu := (h z T hT).1
  have hv : 0 ≤ residualFloor / T := div_nonneg residualFloor_pos.le hT.le
  have he := live_mass z T
  have a : deficit z T - P (promised z T) ∈ Icc (residualFloor/T) (C/T) :=
    ⟨h₁, by linarith only [hu,h₂,hv,he]⟩
  have b : P (liveAt z T) - deficit z T ∈ Icc (residualFloor/T) (C/T) :=
    ⟨h₂, by linarith only [hu,h₁,hv,he]⟩
  exact ⟨a,b,a,b⟩

/-- The first decision uses the through-time meeting of the two bounds
(`Pocket.decision_rule`). Its tail is identified at each deterministic T. -/
theorem decision_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z T, 1 ≤ T →
      P {ω | ENNReal.ofReal T < decisionAt z ω} = P (pending z T) ∧
      P (pending z T) ∈ Icc (c/T) (C/T) := by
  obtain ⟨C,hC,h⟩ := disk_upper
  refine ⟨2*residualFloor,C,by have := residualFloor_pos; positivity,hC,fun z T ht => ?_⟩
  have hT := zero_lt_one.trans_le ht
  obtain ⟨h₁,h₂,_⟩ := two_remainders z ht
  exact ⟨measureReal_congr (decision_event z hT.le),
    by rw [mul_div_assoc]; linarith only [h₁,h₂,live_mass z T],(h z T hT).1⟩

theorem wait_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ t₀, 0 < t₀ → ∃ c : ℝ, 0 < c ∧
      ∀ z T, max 1 t₀ ≤ T →
        c / √T ≤ P (joint z t₀ T) ∧
        P (joint z t₀ T) ≤ P (promised z T) ∧
        P (promised z T) ≤ deficit z T ∧
        deficit z T ≤ P (liveAt z T) ∧ P (liveAt z T) ≤ C / √T := by
  obtain ⟨C,hC,h⟩ := disk_upper
  refine ⟨C,hC,fun t₀ ht₀ => ?_⟩
  obtain ⟨c,hc,hl⟩ := early_current ht₀
  refine ⟨c,hc,fun z T ht => ?_⟩
  have hT := zero_lt_one.trans_le (le_of_max_le_left ht)
  obtain ⟨ha,hb,hd,_⟩ := hl z T ht
  exact ⟨ha,hb,(le_add_of_nonneg_right (div_nonneg residualFloor_pos.le hT.le)).trans hd,
    (h z T hT).2⟩

/-- No early cut appears in the two current-probability comparisons. -/
theorem current_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z T, 1 ≤ T →
      c / √T ≤ P (promised z T) ∧ P (promised z T) ≤ deficit z T ∧
      deficit z T ≤ P (liveAt z T) ∧ P (liveAt z T) ≤ C / √T := by
  obtain ⟨C,hC,h⟩ := wait_bounds
  obtain ⟨c,hc,hl⟩ := h 1 zero_lt_one
  refine ⟨c,C,hc,hC,fun z T ht => ?_⟩
  obtain ⟨ha,hb,hd⟩ := hl z T (max_le ht ht)
  exact ⟨ha.trans hb,hd⟩

end RsaFormal.ForceFront.DiskDecision
