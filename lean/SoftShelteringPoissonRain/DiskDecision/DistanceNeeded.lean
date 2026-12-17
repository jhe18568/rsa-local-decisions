import SoftShelteringPoissonRain.DiskDecision.FillerEvent
import SoftShelteringPoissonRain.DiskDecision.LastClearance

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


open scoped Topology
open Filled

variable {α v T : ℝ}

theorem inward_probability (z) (hT : 6 ≤ T) :
    48 * delayedFloor 0 * cutSize T ≤ (law plane).real (filledLate z (cutSize T) T) := by
  have ht : 0+6 ≤ T := by linarith
  have hm := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (delayed_inward z hT))
  refine le_trans (le_of_eq ?_) ((delayed_mass z le_rfl ht).trans hm)
  unfold cutSize
  ring

theorem inward_number (z v T) :
    law plane (filledLate z v T) ≤ number (Rule.after (Inward z v) lastTime T) := by
  rw [← lintegral_indicator_one (filledLate_meas _ _ _),number,average]
  apply lintegral_mono
  intro ω
  by_cases h : ω ∈ filledLate z v T
  · rw [indicator_of_mem h,Pi.one_apply]
    obtain ⟨q,hq,he,ht⟩ := h
    exact ENNReal.le_tsum (f := fun _ => 1)
      (⟨q,q,⟨hq,he,ht⟩,rfl⟩ : ↥(keys (Rule.after (Inward z v) lastTime T) id (raw ω)))
  · rw [indicator_of_notMem h]; exact bot_le

def inwardMoment (z : Point) (v α : ℝ) := average (Inward z v) id
  (fun q => ENNReal.ofReal ((1+lastTime q)^α))

theorem inward_measurable (z v α) :
    Measurable (fun ω => tally (Inward z v) id
      (fun q => ENNReal.ofReal ((1+lastTime q)^(α:ℝ))) (raw ω)) :=
  tally_meas (inward_meas _ _) measurable_id
    (((measurable_const.add lastTime_meas).pow_const α).ennreal_ofReal)

theorem inward_moment (z v) (hT : 0 < T) (ha : 0 < α) :
    ENNReal.ofReal (T^α) * law plane (filledLate z v T) ≤ inwardMoment z v α := by
  rw [← lintegral_indicator_one (filledLate_meas _ _ _),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,inwardMoment,average]
  apply lintegral_mono
  intro ω
  dsimp only
  by_cases h : ω ∈ filledLate z v T
  · rw [indicator_of_mem h,Pi.one_apply,mul_one]
    obtain ⟨q,hq,he,ht⟩ := h
    refine le_trans ?_ (ENNReal.le_tsum (f := fun a : ↥(keys (Inward z v) id (raw ω)) =>
      ENNReal.ofReal ((1+lastTime a.val)^α)) ⟨q,q,⟨hq,he⟩,rfl⟩)
    exact ENNReal.ofReal_le_ofReal (rpow_le_rpow hT.le
      (ht.le.trans (le_add_of_nonneg_left zero_le_one)) ha.le)
  · rw [indicator_of_notMem h,mul_zero]; exact bot_le

theorem cutSize_tends : Tendsto cutSize atTop (𝓝 0) := by
  have h := tendsto_sqrt_atTop.const_mul_atTop (show (0:ℝ) < 48 by norm_num)
  exact (tendsto_const_nhds (x := (1:ℝ))).div_atTop h

/-- For every positive exponent and arbitrarily small band, there are
strictly acute, initially empty circles with a too-late fourth winner.
The event can be chosen at v = 1/(48 sqrt T), at all sufficiently late
T. This does not concern a fourth label constrained to lie outside. -/
theorem distance_needed (z : Point) (ha : 0 < α) (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T in atTop, let v := cutSize T
      v ∈ Ioo 0 ε ∧
      ENNReal.ofReal (C*v*T^(-α)) < number (Rule.after (Inward z v) lastTime T) ∧
      ENNReal.ofReal (C*v) < inwardMoment z v α := by
  let b := 48 * delayedFloor 0
  have hb : 0 < b := mul_pos (by norm_num) (delayedFloor_pos _)
  have ht : Tendsto (fun t : ℝ => C * t^(-α)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop ha).const_mul C
  filter_upwards [eventually_ge_atTop (6:ℝ),cutSize_tends.eventually (gt_mem_nhds he),
    ht.eventually (gt_mem_nhds hb)] with T hT hv hu
  have hT' : 0 < T := by linarith
  have hp := (cut_bounds (show 1 ≤ T by linarith)).1
  have h₁ : C * T^(-α) < b := hu
  have hh : ENNReal.ofReal (b*cutSize T) ≤ law plane (filledLate z (cutSize T) T) := by
    have h := ENNReal.ofReal_le_ofReal (inward_probability z hT)
    rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
  have h₂ : C*cutSize T*T^(-α) < b*cutSize T := by
    rw [mul_right_comm]
    exact mul_lt_mul_of_pos_right h₁ hp
  have h₃ : C*cutSize T < T^α * (b*cutSize T) := by
    rw [rpow_neg hT'.le,← div_eq_mul_inv,div_lt_iff₀ (rpow_pos_of_pos hT' _)] at h₂
    exact h₂.trans_eq (mul_comm _ _)
  have hpos := mul_pos hb hp
  refine ⟨⟨hp,hv⟩,((ENNReal.ofReal_lt_ofReal_iff hpos).mpr h₂).trans_le
    (hh.trans (inward_number _ _ _)),?_⟩
  refine ((ENNReal.ofReal_lt_ofReal_iff (mul_pos (rpow_pos_of_pos hT' _) hpos)).mpr h₃).trans_le ?_
  rw [ENNReal.ofReal_mul (rpow_pos_of_pos hT' _).le]
  exact (mul_le_mul_right hh _).trans (inward_moment _ _ hT' ha)

end RsaFormal.ForceFront.DiskDecision
