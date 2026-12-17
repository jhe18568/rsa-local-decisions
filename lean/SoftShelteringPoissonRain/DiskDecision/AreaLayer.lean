import SoftShelteringPoissonRain.DiskDecision.GroundMean

/-! # Expected undecided area on a layer of the common square free area -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


def groundLayer (d : Bool) (h : ℝ) (X : Sky) :=
  if squareMass X < π/16*h^2 then groundMass d X else 0

variable {s T h : ℝ}

theorem groundLayer_meas (d h) (hs : 0 ≤ s) :
    AEMeasurable (fun x => groundLayer d h (raw x)) (old plane s) := by
  have hg : AEMeasurable (fun x => groundMass d (raw x)) (old plane s) := by
    simpa only [windowPrice,mul_zero,neg_zero,exp_zero,ENNReal.ofReal_one,one_mul] using
      windowPrice_meas d hs 0
  have hm : MeasurableSet {x | squareMass (raw x) < π/16*h^2} :=
    measurableSet_lt squareMass_meas measurable_const
  exact hg.indicator hm

theorem groundLayer_le (d h X) : groundLayer d h X ≤ 1 := by
  unfold groundLayer
  split
  · exact groundMass_le _ _
  · exact bot_le

theorem layer_le_peaks (d : Bool) (hs : 0 ≤ s) (hh : Small h) :
    (∫⁻ x, groundLayer d h (raw x) ∂old plane s) ≤
      ∫⁻ ω, peakPrice d s h ω ∂law plane := by
  have hp : MeasurePreserving (cut (earlier s)) (law plane) (old plane s) :=
    cut_law_raw _ (earlier_meas _)
  have hm := groundLayer_meas d h hs
  rw [← hp.map_eq] at hm ⊢
  rw [lintegral_map' hm hp.measurable.aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [ground_prices d s] with ω he
  rw [raw_cut,groundLayer]
  split
  · exact he h hh (by assumption)
  · exact bot_le

/-- No spatial conditional expectations are imposed on a selected hole
or on the location where its clearance is largest. -/
theorem mean_layer (d : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ s h : ℝ, 0 ≤ s → 0 < h →
      (∫⁻ x, groundLayer d h (raw x) ∂old plane s) ≤ ENNReal.ofReal (C*h^degree d) := by
  obtain ⟨ε,C,hε,hC,hb⟩ := mean_price d
  have he := hε.1.1
  refine ⟨C+1/ε^degree d,by positivity,fun s h hs hh => ?_⟩
  rcases le_total h ε with ht|ht
  · have h₁ := layer_le_peaks d hs (small_mono hε ⟨hh,ht⟩)
    exact (h₁.trans (hb s h ⟨hh,ht⟩)).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)))
  · refine (lintegral_mono (μ := old plane s) (fun x => groundLayer_le d h (raw x))).trans ?_
    rw [lintegral_const,measure_univ,mul_one,ENNReal.one_le_ofReal]
    have hp := pow_le_pow_left₀ he.le ht (degree d)
    rw [add_mul,div_mul_eq_mul_div,one_mul]
    exact le_add_of_nonneg_of_le (by positivity) ((le_div_iff₀ (by positivity)).mpr
      (by rwa [one_mul]))

theorem area_layers (d : Bool) (ht : 0 < T) (X : Sky) :
    windowPrice d (T/257) X ≤ ∑' j : ℕ,
      ENNReal.ofReal (exp (-(j:ℝ))) * groundLayer d (radiusCut T j) X := by
  let u := squareMass X
  let j := ⌊u*(T/257)⌋₊
  have hu : 0 ≤ u := measureReal_nonneg
  refine le_trans ?_ (ENNReal.le_tsum j)
  rw [groundLayer,ite_eq_left (cut_covers ht u),windowPrice]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
    (neg_le_neg (Nat.floor_le (by positivity : 0 ≤ u*(T/257)))))) _

end RsaFormal.ForceFront.DiskDecision
