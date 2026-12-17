import SoftShelteringPoissonRain.DiskDecision.GroundTotals

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {C h : ℝ} {s : ℝ} {z : Point}

theorem mean_counts :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ z s h, h ∈ Icc 0 ε →
      (∫⁻ ω, peakCount z s h (raw ω) ∂law plane) ≤ ENNReal.ofReal (C*h) ∧
      (∀ u, 0 ≤ u → (∫⁻ ω, flatCount z s h u (raw ω) ∂law plane) ≤ ENNReal.ofReal (C*h*u)) ∧
      (∫⁻ ω, distanceTotal z s h (raw ω) ∂law plane) ≤ ENNReal.ofReal (C*h^2) := by
  obtain ⟨ε,C,he,hC,hb⟩ := peak_bounds
  refine ⟨ε,C,he,hC,fun z s h hh => ?_⟩
  obtain ⟨hp,hf,hd⟩ := hb z s h hh
  refine ⟨?_,fun u hu => ?_,hd⟩
  · exact (average_ncard (three_local _ _ _) peakKey).le.trans hp
  · exact (average_ncard (thin_local _ _ _ _) peakKey).le.trans (hf u hu)

theorem diameter_term (hC : 0 < C) (hh : 0 < h) (j : ℕ) :
    ENNReal.ofReal (2^(j+1)*h) * ENNReal.ofReal (C*h*thinWidth j) =
      ENNReal.ofReal (2*C*stretch*h^2) * (2:ℝ≥0∞)⁻¹^j := by
  have hs := stretch_pos
  rw [← ENNReal.ofReal_mul (by positivity),
    show (2:ℝ≥0∞)⁻¹^j = ENNReal.ofReal ((2:ℝ)⁻¹^j) by
      rw [ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [thinWidth,pow_succ,inv_pow]
  field_simp

/-- At the j-th scale the length cost doubles, and the admissible
longest-chord height is divided by four. The resulting series is geometric. -/
theorem mean_diameter (hC : 0 < C) (hh : 0 < h)
    (hp : (∫⁻ ω, peakCount z s h (raw ω) ∂law plane) ≤ ENNReal.ofReal (C*h))
    (hf : ∀ u, 0 ≤ u → (∫⁻ ω, flatCount z s h u (raw ω) ∂law plane) ≤
      ENNReal.ofReal (C*h*u)) :
    (∫⁻ ω, diameterTotal z s h (raw ω) ∂law plane) ≤
      ENNReal.ofReal ((C+4*C*stretch)*h^2) := by
  have hs := stretch_pos
  have hm : Measurable (fun ω => ENNReal.ofReal h * peakCount z s h (raw ω)) :=
    measurable_const.mul (peakCount_meas _ _ _)
  have hu (j : ℕ) : Measurable (fun ω => ENNReal.ofReal (2^(j+1)*h) *
      flatCount z s h (thinWidth j) (raw ω)) :=
    measurable_const.mul (flatCount_meas _ _ _ _)
  unfold diameterTotal
  rw [lintegral_add_left hm,lintegral_const_mul _ (peakCount_meas _ _ _),
    lintegral_tsum (fun j => (hu j).aemeasurable)]
  simp_rw [lintegral_const_mul _ (flatCount_meas _ _ _ _)]
  have he j := (mul_le_mul_right (hf _ (thinWidth_pos j).le) _).trans_eq (diameter_term hC hh j)
  refine (add_le_add (mul_le_mul_right hp _) (ENNReal.tsum_le_tsum he)).trans_eq ?_
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two,
    ← ENNReal.ofReal_mul hh.le,← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

theorem mean_price (d : Bool) :
    ∃ ε C : ℝ, Small ε ∧ 0 < C ∧ ∀ s h, h ∈ Ioc 0 ε →
      (∫⁻ ω, peakPrice d s h ω ∂law plane) ≤ ENNReal.ofReal (C*h^degree d) := by
  obtain ⟨a,ha⟩ := small_exists
  obtain ⟨ε,C,he,hC,hb⟩ := mean_counts
  have hε := small_mono ha (show min a ε ∈ Ioc 0 a from
    ⟨lt_min ha.1.1 he,min_le_left _ _⟩)
  cases d
  · refine ⟨_,C,hε,hC,fun s h hh => ?_⟩
    rw [show degree false = 1 from rfl,pow_one]
    exact (hb middlePoint s h ⟨hh.1.le,hh.2.trans (min_le_right _ _)⟩).1
  · have hs := stretch_pos
    refine ⟨_,8*π*((C+4*C*stretch)+C),hε,by positivity,fun s h hh => ?_⟩
    obtain ⟨hp,hf,hd⟩ := hb middlePoint s h ⟨hh.1.le,hh.2.trans (min_le_right _ _)⟩
    have he := mean_diameter hC hh.1 hp hf
    simp only [peakPrice,ite_true,show degree true = 2 from rfl]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left (diameterTotal_meas _ _ _)]
    refine (mul_le_mul_right (add_le_add he hd) _).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

end RsaFormal.ForceFront.DiskDecision
