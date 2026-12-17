import SoftShelteringPoissonRain.Pocket.ChartMass

/-! # Lower mass of the actual protected subevents by integrating the prefix law -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {t T H : ℝ}

def longWait (z : Point) (cross : Bool) (t T : ℝ) :=
  protection z cross t ∩ {ω | ENNReal.ofReal T < clock z cross ω}

def gaussian (u s : ℝ) := exp (-(36*π*s^2*u))

theorem gaussian_meas (u) : Measurable (fun a => gaussian u (gap a)) := by
  have hg : Measurable gap := (measurable_pi_apply 1).fst
  unfold gaussian
  fun_prop

/-- Compare superlevel sets before integrating. The prefix includes the
actual six-drop event, even on levels depending on the aperture. -/
theorem prefix_layer (z : Point) (cross : Bool) (ht : 0 < t) (hT : t ≤ T)
    (hH : H ≤ 1/48) (u : ℝ) :
    density t * ENNReal.ofReal (9/2) * (volume.restrict (chart z cross H)) {a | u < gaussian (T-t) (gap a)} ≤
      (old plane t).restrict (realized z cross t)
        {x | u < exp (-(openRate z x * (T-t)))} := by
  let B := {a | u < gaussian (T-t) (gap a)} ∩ chart z cross H
  have hm := measurableSet_lt (measurable_const (a := u)) (gaussian_meas (T-t))
  have hn : MeasurableSet {x | u < exp (-(openRate z x * (T-t)))} := measurableSet_lt (measurable_const (a := u))
    (((openRate_meas z).mul_const (T-t)).neg.exp)
  rw [Measure.restrict_apply hm,Measure.restrict_apply hn]
  have hb : MeasurableSet B := hm.inter (chart_meas _ _ _)
  have hv : B ⊆ {a | Valid a} := fun _ ha => chart_valid hH ha.2
  have hc : contained (layout '' B) z := fun _ h =>
    placed hH z cross _ (image_mono (show B ⊆ chart z cross H from inter_subset_right) h)
  rw [mul_assoc]
  refine (mul_le_mul_right (jacobian_volume hb hv).1 (density t)).trans ?_
  rw [← prefix_law (layout_meas hb hv) hc ht]
  apply measure_mono_ae
  filter_upwards [old_regular (arena z) plane_meas t,old_support plane t] with x hr ho
  rintro ⟨v,hv',h⟩
  obtain ⟨a,ha,he⟩ := h.1.1
  have hf := chart_fits hH ha.2
  have hi : inOrder {layout a} t v := ⟨he.symm,h.1.2⟩
  obtain ⟨hp,hw⟩ := initial_six hf hr ho hi (exact_row hc hv' h)
  have he' : openRate z x = size a := by
    rw [openRate,recover_hole hf (seen_legal hr) hp hw]; rfl
  have ha' : a ∈ chart z cross (1/48) :=
    ⟨ha.2.1,⟨ha.2.2.1.1,ha.2.2.1.2.trans_le hH⟩,ha.2.2.2⟩
  refine ⟨?_,v,hv',⟨⟨a,ha',he⟩,h.1.2⟩,h.2⟩
  rw [mem_ofPred_eq,he']
  exact ha.1.trans_le (exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right hf.1.volume_bounds.2 (sub_nonneg.mpr hT))))

theorem protected_mixture (z : Point) (cross : Bool) (ht : 0 < t) (hT : t ≤ T)
    (hH : H ≤ 1/48) :
    jacobianFactor t * (∫⁻ s in Ioo 0 H, kernel t T s * ENNReal.ofReal (weight cross s)) ≤
      law plane (longWait z cross t T) := by
  have h : density t * ENNReal.ofReal (9/2) * (∫⁻ a in chart z cross H, kernel t T (gap a)) ≤
      ∫⁻ x in realized z cross t, noArrival (openRate z x) (T-t) ∂old plane t := by
    change density t * ENNReal.ofReal (9/2) * (∫⁻ a in chart z cross H, ENNReal.ofReal (gaussian (T-t) (gap a))) ≤
      ∫⁻ x in realized z cross t, ENNReal.ofReal (exp (-(openRate z x * (T-t)))) ∂old plane t
    rw [lintegral_eq_lintegral_meas_lt _ (f := fun a => gaussian (T-t) (gap a))
        (Eventually.of_forall fun _ => (exp_pos _).le) (gaussian_meas _).aemeasurable,
      lintegral_eq_lintegral_meas_lt _ (f := fun x => exp (-(openRate z x * (T-t))))
        (Eventually.of_forall fun _ => (exp_pos _).le)
        (((openRate_meas z).mul_const _).neg.exp).aemeasurable,
      ← lintegral_const_mul' _ _ (show density t * ENNReal.ofReal (9/2) ≠ ⊤ by
        unfold density; finiteness)]
    exact lintegral_mono (prefix_layer z cross ht hT hH)
  have he := prefix_clock z cross ht hT MeasurableSet.univ
  rw [univ_inter] at he
  rw [mixture_box z cross hH (kernel_meas t T),← he] at h
  rw [jacobianFactor,mul_assoc]
  exact h

end RsaFormal.ForceFront.Pocket
