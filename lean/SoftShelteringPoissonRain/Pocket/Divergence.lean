import SoftShelteringPoissonRain.Pocket.Bounds

/-! # Finite almost surely with infinite conditional mean -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

open ProbabilityTheory
variable {z : Point} {t T : ℝ}

def given (z : Point) (t : ℝ) := cond (law plane) (promised z t)

def remaining (z : Point) (t : ℝ) (ω : Sample) := tau z ω - ENNReal.ofReal t

theorem promise_pos (z : Point) (ht : 0 < t) : 0 < law plane (promised z t) := by
  have hh := guaranteed_tail z ht (le_max_left t 1) (le_max_right t 1)
  have hp : 0 < (law plane).real (joint z t (max t 1)) :=
    (div_pos (constant_pos ht false) (sqrt_pos.mpr (lt_max_of_lt_left ht))).trans_le hh
  exact (ENNReal.toReal_pos_iff.mp hp).1.trans_le (measure_mono inter_subset_left)

theorem remaining_finite (z : Point) (ht : 0 < t) :
    ∀ᵐ ω ∂given z t, tau z ω < ⊤ ∧ remaining z t ω < ⊤ := by
  have hh : ∀ᵐ ω ∂given z t, ω ∈ promised z t :=
    ae_cond_of_forall_mem (promised_meas z t) fun _ h => h
  have ha : given z t ≪ law plane := cond_absolutelyContinuous
  filter_upwards [hh,ha.ae_le (finite_on_promise z ht.le)] with ω h h'
  exact ⟨(h' h).lt_top,lt_of_le_of_lt tsub_le_self (h' h).lt_top⟩

theorem conditional_tail (z : Point) (ht : 0 < t) (hT : 1 ≤ T) :
    ENNReal.ofReal (constant t false / √(1+t) / √T) ≤
      given z t {ω | T < (remaining z t ω).toReal} := by
  have hp := zero_lt_one.trans_le hT
  have he : constant t false / √(1+t) / √T ≤ (law plane).real (joint z t (T+t)) := by
    rw [div_div]
    refine le_trans ?_ (guaranteed_tail z ht (by linarith) (by linarith))
    have hs : √(T+t) ≤ √(1+t) * √T := by
      rw [← sqrt_mul (by positivity)]
      exact sqrt_le_sqrt (by nlinarith)
    exact div_le_div_of_nonneg_left (constant_pos ht false).le (by positivity) hs
  have hh := ENNReal.ofReal_le_ofReal he
  rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
  rw [given,cond_apply (promised_meas z t)]
  refine hh.trans (le_trans (measure_mono_ae ?_) (le_mul_of_one_le_left' (ENNReal.one_le_inv.mpr prob_le_one)))
  filter_upwards [finite_on_promise z ht.le] with ω h
  rintro ⟨h₁,h₂⟩
  refine ⟨h₁,?_⟩
  change T < (remaining z t ω).toReal
  rw [← ENNReal.ofReal_lt_iff_lt_toReal (b := remaining z t ω) hp.le
    ((lt_of_le_of_lt (tsub_le_self : remaining z t ω ≤ tau z ω) (h h₁).lt_top).ne),
    remaining,lt_tsub_iff_right,← ENNReal.ofReal_add hp.le ht.le]
  exact h₂

theorem conditional_diverges (z : Point) (ht : 0 < t) :
    (∫⁻ ω, remaining z t ω ∂given z t) = ⊤ := by
  have hm : Measurable (fun ω => (remaining z t ω).toReal) :=
    ((tau_meas z).sub measurable_const).ennreal_toReal
  have hp : 0 < constant t false / √(1+t) := div_pos (constant_pos ht false) (by positivity)
  have he := expected_saturation_time_eq_top (given z t) (T := fun ω => (remaining z t ω).toReal)
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hm.aemeasurable hp
    (fun _ h => conditional_tail z ht h)
  exact top_unique (he.symm.trans_le (lintegral_mono fun _ => ENNReal.ofReal_toReal_le))

theorem inverse_tail {k : ℝ} (hk : 0 < k) :
    (∫⁻ t in Ioi (1:ℝ), ENNReal.ofReal (k/t)) = ⊤ := by
  by_contra h
  have hi : IntegrableOn (fun t => k / t) (Ioi 1) volume := by
    refine ⟨(measurable_const.div measurable_id).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal ?_).mpr (lt_top_iff_ne_top.mpr h)⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact div_nonneg hk.le (zero_le_one.trans ht.le)
  apply not_integrableOn_Ioi_rpow_of_neg_one_le (a := 1) (s := -1) le_rfl
  refine IntegrableOn.congr_fun (hi.div_const k) ?_ measurableSet_Ioi
  intro t ht
  simp only [rpow_neg_one]
  field_simp

theorem decision_diverges (z : Point) :
    (∫⁻ ω, decisionAt z ω ∂law plane) = ⊤ := by
  let k := constant 1 true
  have hk : 0 < k := constant_pos zero_lt_one true
  have ht (u : ℝ) (hu : 1 ≤ u) : ENNReal.ofReal (k/u) ≤
      law plane {ω | u < (decisionAt z ω).toReal} := by
    have hp := zero_le_one.trans hu
    have hh := ENNReal.ofReal_le_ofReal (pending_tail z zero_lt_one hu hu)
    rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),← measure_congr (decision_event z hp)] at hh
    refine hh.trans_eq (measure_congr ?_)
    filter_upwards [decides z] with ω hw
    exact propext (ENNReal.ofReal_lt_iff_lt_toReal hp hw.2.1)
  have he := lintegral_eq_lintegral_meas_lt (law plane) (f := fun ω => (decisionAt z ω).toReal)
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    (decision_meas z).ennreal_toReal.aemeasurable
  apply top_unique
  refine le_trans ?_ (lintegral_mono fun _ => ENNReal.ofReal_toReal_le)
  rw [he,← inverse_tail hk]
  exact (setLIntegral_mono' measurableSet_Ioi fun u hu => ht u (le_of_lt hu)).trans
    (lintegral_mono_set (Ioi_subset_Ioi zero_le_one))

end RsaFormal.ForceFront.Pocket
