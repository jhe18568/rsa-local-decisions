import SoftShelteringPoissonRain.DiskDecision.MixedShells

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


/-- All three sums use distinct centers in the same ten-unit window. The
pairs are ordered. The constants are independent of both the point and
the deterministic observation time. -/
theorem peak_bounds :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ z s h, h ∈ Icc 0 ε →
      (∫⁻ ω, ((peaks z s h (raw ω)).ncard : ℝ≥0∞) ∂law plane) ≤ ENNReal.ofReal (C*h) ∧
      (∀ u, 0 ≤ u → (∫⁻ ω, ((thinPeaks z s h u (raw ω)).ncard : ℝ≥0∞) ∂law plane) ≤
        ENNReal.ofReal (C*h*u)) ∧
      (∫⁻ ω, ∑' a : ↥(pairsAt z s h h univ (raw ω)), ENNReal.ofReal
        (euclid a.val.1 a.val.2) ∂law plane) ≤ ENNReal.ofReal (C*h^2) := by
  obtain ⟨ε,C,he,hC,hb⟩ := single_counts
  obtain ⟨δ,B,hd,hB,hs⟩ := distance_sum
  refine ⟨min ε δ,C+B,lt_min he hd,add_pos hC hB,fun z s h hh => ?_⟩
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hh.2
  obtain ⟨ha,hc⟩ := hb z s _ ⟨hh.1,h₁⟩
  have he' : C*h ≤ (C+B)*h := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le) hh.1
  refine ⟨ha.trans (ENNReal.ofReal_le_ofReal he'),fun u hu =>
    (hc u hu).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right he' hu)),?_⟩
  rw [← pairSum_distance]
  refine (hs z s h h ⟨hh.1,le_rfl⟩ h₂).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (sq_nonneg h)

/-- In particular, exact diameter supports at a peak contribute zero
almost surely. Degenerate faces were retained in the closed rank tests. -/
theorem diameter_null :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z s h, h ∈ Icc 0 ε →
      ∀ᵐ ω ∂law plane, thinPeaks z s h 0 (raw ω) = ∅ := by
  obtain ⟨ε,C,he,_,hb⟩ := peak_bounds
  refine ⟨ε,he,fun z s h hh => ?_⟩
  have hz := (hb z s h hh).2.1 0 le_rfl
  rw [mul_zero,ENNReal.ofReal_zero,← show _ =
    (∫⁻ ω, ((thinPeaks z s h 0 (raw ω)).ncard : ℝ≥0∞) ∂law plane) from
      average_ncard (thin_local z s h 0) peakKey] at hz
  have hm := tally_meas (thin_meas z s h 0) peakKey_meas (measurable_const (a := (1:ℝ≥0∞)))
  have ha := (lintegral_eq_zero_iff hm).mp (le_bot_iff.mp hz)
  filter_upwards [ha,regular (arena z) plane_meas] with ω hw hr
  have hf := keys_finite hr (thin_local z s h 0) peakKey
  rw [tally_count hr (thin_local z s h 0),Pi.zero_apply,Nat.cast_eq_zero] at hw
  exact (Set.ncard_eq_zero hf).mp hw

end RsaFormal.ForceFront.DiskDecision
