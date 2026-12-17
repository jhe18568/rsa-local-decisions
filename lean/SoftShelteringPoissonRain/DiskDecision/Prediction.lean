import SoftShelteringPoissonRain.DiskDecision.Worlds

/-! # Forecast uncertainty, Bayes risk and two-world disagreement before any upper-tail estimate -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {t p : ℝ}

theorem bayesRisk_meas (z) : Measurable (bayesRisk z) :=
  ((forecast_joint z).min (measurable_const.sub
    (forecast_joint z))).stronglyMeasurable.integral_prod_right'.measurable

theorem after_joint : Measurable (fun w : ℝ × Sample => cut (byTime w.1)ᶜ w.2) := by
  have h : MeasurableSet {w : ℝ × Atom | w.2 ∈ (byTime w.1)ᶜ} :=
    (measurableSet_le measurable_snd.snd measurable_fst).compl
  have hm := keep_joint (D := fun u => (byTime u)ᶜ) h
  exact Measurable.of_eval fun k =>
    hm.comp (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))

theorem world_joint (i) : Measurable (fun w : ℝ × Trial => world w.1 i w.2) := by
  have hm : Measurable (fun p : ℝ × Trial => selectPair i p.2) :=
    (select_law i).measurable.comp measurable_snd
  exact paste_meas.comp ((arrivals_joint.comp (measurable_fst.prodMk hm.fst)).prodMk
    (after_joint.comp (measurable_fst.prodMk hm.snd)))

theorem disagreement_meas (z) : Measurable (disagreement z) := by
  have h (i) : MeasurableSet {w : ℝ × Trial | w.2 ∈ outcome z w.1 i} :=
    (finalHit_meas z).preimage (world_joint i)
  have hd : MeasurableSet {w : ℝ × Trial | w.2 ∈ different z w.1} :=
    ((h true).inter (h false).compl).union ((h true).compl.inter (h false))
  exact (measurable_measure_prodMk_left (ν := coupled) hd).ennreal_toReal

theorem two_losses (h : p ∈ Icc (0:ℝ) 1) :
    smaller p ≤ 2 * (p * (1-p)) ∧ 2 * (p * (1-p)) ≤ 2 * smaller p := by
  obtain ⟨h₁,h₂⟩ := h
  rcases le_total p (1-p) with he | he
  · rw [smaller,min_eq_left he]
    constructor <;> nlinarith
  · rw [smaller,min_eq_right he]
    constructor <;> nlinarith

theorem on_uncertain (z t x) :
    2 * smaller (forecast z t x) ≤ (uncertain z t).indicator (fun _ => (1:ℝ)) x := by
  obtain ⟨hl,hu⟩ := forecast_bounds z t x
  by_cases h : x ∈ uncertain z t
  · rw [indicator_of_mem h,smaller]
    linarith only [min_le_left (forecast z t x) (1-forecast z t x),
      min_le_right (forecast z t x) (1-forecast z t x)]
  · rw [indicator_of_notMem h,smaller]
    have he : forecast z t x = 0 ∨ forecast z t x = 1 := by
      by_contra! hh
      exact h ⟨hl.lt_of_ne hh.1.symm,hu.lt_of_ne hh.2⟩
    rcases he with he | he <;> simp [he]

theorem prediction_chain (z : Point) (ht : 0 ≤ t) :
    bayesRisk z t ≤ disagreement z t ∧ disagreement z t ≤ 2 * bayesRisk z t ∧
      2 * bayesRisk z t ≤ (law plane).real (pending z t) := by
  let g := fun x => 2 * (forecast z t x * (1-forecast z t x))
  have h (x) := two_losses (forecast_bounds z t x)
  have hi := risk_integrable z t
  have hr := hi.const_mul 2
  have hg : Integrable g (law plane) := by
    have hm := forecast_meas z t
    refine Integrable.of_bound (measurable_const.mul (hm.mul
      (measurable_const.sub hm))).aestronglyMeasurable 2 (Eventually.of_forall fun x => ?_)
    have hh : 0 ≤ smaller (forecast z t x) :=
      le_min (forecast_bounds z t x).1 (sub_nonneg.mpr (forecast_bounds z t x).2)
    rw [Real.norm_of_nonneg (hh.trans (h x).1)]
    exact (h x).2.trans (by unfold smaller; linarith only [min_le_left (forecast z t x) (1-forecast z t x),
      (forecast_bounds z t x).2])
  have hm := ((poses_le z t).trans (information_order z t).2.2) _ (uncertain_meas z t)
  rw [disagreement_formula z ht,bayesRisk,← integral_const_mul,← integral_const_mul]
  refine ⟨integral_mono hi hg fun x => (h x).1,integral_mono hg hr fun x => (h x).2,
    (integral_mono hr ((integrable_const 1).indicator hm) (on_uncertain z t)).trans_eq ?_⟩
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one,
    measureReal_congr (uncertain_ae z ht)]

theorem on_balanced (z t x) :
    (balanced z t).indicator (fun _ => (1/576:ℝ)) x ≤ smaller (forecast z t x) := by
  by_cases h : x ∈ balanced z t
  · rw [indicator_of_mem h]
    exact le_min h.1 (by linarith only [h.2])
  · rw [indicator_of_notMem h]
    exact le_min (forecast_bounds z t x).1 (sub_nonneg.mpr (forecast_bounds z t x).2)

/-- This argument needs only the six-disk lower bound. -/
theorem prediction_floor (z : Point) (ht : 1 ≤ t) :
    (bandConstant 1 / 576)/t ≤ bayesRisk z t ∧
    (bandConstant 1 / 576)/t ≤ disagreement z t := by
  have hm := ((poses_le z t).trans (information_order z t).2.2) _ (balanced_meas z t)
  have hi := integral_mono ((integrable_const _).indicator hm)
    (risk_integrable z t) (on_balanced z t)
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul] at hi
  have hl : (bandConstant 1 / 576)/t ≤ bayesRisk z t := by
    rw [div_right_comm,div_eq_mul_one_div (bandConstant 1/t)]
    exact (mul_le_mul_of_nonneg_right (balanced_tail z zero_lt_one ht ht).1
      (by norm_num : 0 ≤ (1/576:ℝ))).trans hi
  exact ⟨hl,hl.trans (prediction_chain z (zero_le_one.trans ht)).1⟩

theorem prediction_diverges (z : Point) :
    (∫⁻ t in Ioi (1:ℝ), ENNReal.ofReal (bayesRisk z t)) = ⊤ ∧
    (∫⁻ t in Ioi (1:ℝ), ENNReal.ofReal (disagreement z t)) = ⊤ := by
  have h := (inverse_tail (div_pos (bandConstant_pos zero_lt_one) (by norm_num :
    (0:ℝ) < 576))).symm.le
  exact ⟨top_unique (h.trans (setLIntegral_mono' measurableSet_Ioi fun t ht =>
      ENNReal.ofReal_le_ofReal (prediction_floor z ht.le).1)),
    top_unique (h.trans (setLIntegral_mono' measurableSet_Ioi fun t ht =>
      ENNReal.ofReal_le_ofReal (prediction_floor z ht.le).2))⟩

end RsaFormal.ForceFront.DiskDecision
