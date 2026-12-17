import SoftShelteringPoissonRain.Pocket.Events

/-! # The aperture mixture for both histories on the real infinite-plane process -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {z : Point} {t T H : ℝ} {cross : Bool}

def candidates (z : Point) (cross : Bool) (H T : ℝ) :=
  {v : Box × Sample | v.1 ∈ chart z cross H ∧ quiet v.1 T (raw v.2)}

theorem candidates_meas (z cross H T) : MeasurableSet (candidates z cross H T) :=
  ((chart_meas _ _ _).preimage measurable_fst).inter (quiet_meas _).setOf

theorem candidates_lower (z : Point) (cross : Bool) (ht : 0 < t) (hT : t ≤ T) (hH : H ≤ 1/48) :
    ∀ᵐ y ∂fresh plane t, density t * volume {a | (a,y) ∈ candidates z cross H T} ≤
      14^12 * old plane t {x | result z t T cross (raw x ∪ raw y)} := by
  filter_upwards [reverse_ae z t,fresh_support plane t] with y hy hf
  let B := {a | (a,y) ∈ candidates z cross H T}
  have hb : MeasurableSet B := (candidates_meas z cross H T).preimage measurable_prodMk_right
  have hs : B ⊆ chart z cross H := fun _ h => h.1
  have hv : B ⊆ {a | Valid a} := fun _ h => chart_valid hH h.1
  have hc : contained (layout '' B) z := fun _ h => placed hH z cross _ (image_mono hs h)
  have he : density t * volume (layout '' B) ≤
      old plane t {x | result z t T cross (raw x ∪ raw y)} := by
    rw [← prefix_law (layout_meas hb hv) hc ht]
    apply measure_mono_ae
    filter_upwards [hy,old_support plane t] with x hx ho
    rintro ⟨v,hv',h⟩
    obtain ⟨a,hb',ha⟩ := h.1.1
    have hx' : inOrder {layout a} t v := ⟨ha.symm,h.1.2⟩
    have h₁ := chart_fits hH hb'.1
    obtain ⟨hi,hw⟩ := initial_six h₁ (hx.sub subset_union_left) ho hx' (exact_row hc hv' h)
    exact ensure h₁ cross hb'.1.1 hx ⟨ho,hf⟩ hi hw hT hb'.2
  exact (mul_le_mul_right (layout_lower hv) (density t)).trans
    ((mul_left_comm _ _ _).trans_le (mul_le_mul_right he _))

theorem integrate_candidates (z : Point) (cross : Bool) (ht : 0 < t) (hT : t ≤ T) (hH : H ≤ 1/48) :
    density t * (∫⁻ a in chart z cross H, noArrival (size a) (T-t)) ≤
      14^12 * law plane (outcome z t T cross) := by
  let A := candidates z cross H T
  have hm := candidates_meas z cross H T
  have he : ((volume : Measure Box).prod (fresh plane t)) A =
      ∫⁻ a in chart z cross H, noArrival (size a) (T-t) := by
    rw [Measure.prod_apply hm,← lintegral_indicator (chart_meas z cross H)]
    apply lintegral_congr
    intro a
    by_cases h : a ∈ chart z cross H
    · simp only [candidates,preimage_ofPred_eq,h,true_and,indicator_of_mem h]
      exact quiet_law (chart_valid hH h) ht.le hT
    · simp [candidates,h,preimage,indicator]
  rw [← he,Measure.prod_apply_symm hm,joined_law,
    ← lintegral_const_mul _ (measurable_measure_prodMk_right hm),
    ← lintegral_const_mul' _ _ (show (14:ℝ≥0∞)^12 ≠ ⊤ by finiteness)]
  exact lintegral_mono_ae (candidates_lower z cross ht hT hH)

def kernel (t T s : ℝ) := noArrival (36*π*s^2) (T-t)

def prefactor (t : ℝ) := density t * fixedScale / 14^12

theorem prefactor_pos (ht : 0 < t) : 0 < prefactor t :=
  ENNReal.div_pos (ENNReal.mul_pos (density_pos ht).ne' scale_pos.ne').ne' (by finiteness)

theorem prefactor_fin (t : ℝ) : prefactor t ≠ ⊤ := by
  unfold prefactor density fixedScale
  finiteness

theorem kernel_meas (t T) : Measurable (kernel t T) := by
  unfold kernel noArrival
  fun_prop

theorem mixture (z : Point) (cross : Bool) (ht : 0 < t) (hT : t ≤ T) (hH : H ≤ 1/48) :
    prefactor t * (∫⁻ s in Ioo 0 H, kernel t T s * ENNReal.ofReal (weight cross s)) ≤
      law plane (outcome z t T cross) := by
  let f := fun a => noArrival (size a) (T-t)
  have hh : (∫⁻ a in chart z cross H, kernel t T (gap a)) ≤
      ∫⁻ a in chart z cross H, f a := by
    apply setLIntegral_mono' (chart_meas _ _ _)
    intro a ha
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
      (chart_valid hH ha).volume_bounds.2 (sub_nonneg.mpr hT))))
  have hi := (mul_le_mul_right hh (density t)).trans (integrate_candidates z cross ht hT hH)
  rw [mixture_box z cross hH (kernel_meas t T)] at hi
  unfold prefactor
  rw [← ENNReal.mul_le_mul_iff_right (a := 14^12) (by norm_num) (by finiteness),
    ← mul_assoc,mul_comm (14^12),ENNReal.div_mul_cancel (by norm_num) (by finiteness),mul_assoc]
  exact hi

end RsaFormal.ForceFront.Pocket
