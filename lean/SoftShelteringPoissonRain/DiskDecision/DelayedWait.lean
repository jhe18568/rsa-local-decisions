import SoftShelteringPoissonRain.DiskDecision.Delayed

/-! # A guaranteed hit still waiting at T which was undecided at the early cut -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {z : Point} {t T H : ℝ} {x : Sample}

def delayedChart (z : Point) (H : ℝ) := layout '' chart z false H

theorem delayedChart_meas (z) (hH : H ≤ 1/48) : MeasurableSet (delayedChart z H) :=
  layout_meas (chart_meas _ _ _) (fun _ ha => chart_valid hH ha)

theorem delayed_realized (z t) (hH : H ≤ 1/48) :
    delayedSix (delayedChart z H) z t ⊆ realized z false (t+6) := by
  rintro x ⟨v,hv,⟨⟨⟨a,ha,he⟩,hd⟩,hx⟩,_⟩
  have ha' : a ∈ chart z false (1/48) :=
    ⟨ha.1,⟨ha.2.1.1,ha.2.1.2.trans_le hH⟩,ha.2.2⟩
  exact ⟨v,hv,⟨⟨a,ha',he⟩,hd⟩,hx⟩

theorem empty_start (hr : RegularRain (arena z) plane (raw x))
    (hx : cut (earlier (t+6)) x ∈ delayedSix (delayedChart z H) z t) :
    snapshot z t (raw x) = ∅ := by
  obtain ⟨q,_,⟨_,he⟩,hs⟩ := hx
  rw [raw_cut] at he
  apply Finset.eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨ha,u,hu,h⟩ := (before_mem hr).mp hp
  have hh : u < t+6 := by linarith
  obtain ⟨i,hi⟩ := he (a := (p,u)) ⟨⟨hu.1,hh⟩,ha,(hr.2.2 hu.1).2,hh⟩
  have hv := (sixTimes_bounds hs i).1
  rw [hi] at hv
  exact h.not_ge hv.le

theorem delayed_survival (ht : 0 ≤ t) (hT : t+6 ≤ T) (hh : 1 ≤ T)
    (hr : RegularRain (arena z) plane (raw x)) (ho : raw x ⊆ earlier (t+6))
    (hx : x ∈ delayedSix (delayedChart z (cutSize T)) z t) :
    ENNReal.ofReal (exp (-1)) ≤ noArrival (openRate z x) (T-(t+6)) := by
  obtain ⟨v,hv,h,_⟩ := hx
  obtain ⟨a,ha,he⟩ := h.1.1
  have hf := chart_fits (cut_bounds hh).2 ha
  have hi : inOrder {layout a} (t+6) v := ⟨he.symm,h.1.2⟩
  obtain ⟨hp,hw⟩ := initial_six hf hr ho hi
    (exact_row (placed (cut_bounds hh).2 z false) hv h)
  have he' : openRate z x = size a := by
    rw [openRate,recover_hole hf (seen_legal hr) hp hw]; rfl
  rw [he']
  exact (cut_kernel (show 0 < t+6 by linarith) hh ha.2.1).trans
    (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right hf.1.volume_bounds.2 (sub_nonneg.mpr hT)))))

def delayedEvent (z : Point) (t T : ℝ) := {ω |
  cut (earlier (t+6)) ω ∈ delayedSix (delayedChart z (cutSize T)) z t ∧
    ENNReal.ofReal T < tau z ω}

theorem delayed_start (z) (ht : 0 ≤ t) (hT : t+6 ≤ T) :
    ENNReal.ofReal (exp (-1)) * (ENNReal.ofReal (exp (-(9*π*(t+6)))) *
      volume (delayedChart z (cutSize T))) ≤
      law plane (delayedEvent z t T) := by
  have hh : 1 ≤ T := by linarith
  have hH := (cut_bounds hh).2
  have ht' : 0 < t+6 := by linarith
  have ha := delayedChart_meas z hH
  have hm := delayedSix_meas ha z t
  have he := prefix_clock z false ht' hT hm
  rw [inter_eq_self_of_subset_left (delayed_realized z t hH)] at he
  rw [← delayed_prefix ha (placed hH z false) ht,← setLIntegral_const]
  refine le_trans ?_ he.ge
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae (old_regular (arena z) plane_meas (t+6)),
      ae_restrict_of_ae (old_support plane (t+6))] with x hx hr ho
    exact delayed_survival ht hT hh hr ho hx

theorem delayed_subset (z) (ht : 0 ≤ t) (hT : t+6 ≤ T) :
    delayedEvent z t T ≤ᵐ[law plane] pending z t ∩ promised z T := by
  have hH := (cut_bounds (show 1 ≤ T by linarith)).2
  have ht' : 0 < t+6 := by linarith
  filter_upwards [regular (arena z) plane_meas,protected_promise z (t+6),preserved ht'.le hT z]
    with ω hr hp hs
  rintro ⟨ha',htau⟩
  refine ⟨?_,hs ⟨hp (delayed_realized z t hH ha'),htau⟩⟩
  change snapshot z t (raw ω) ∈ (query z).A
  rw [empty_start hr ha']
  exact initial_pending z

theorem delayed_wait (z) (ht : 0 ≤ t) (hT : t+6 ≤ T) :
    ENNReal.ofReal (exp (-1)) * (ENNReal.ofReal (exp (-(9*π*(t+6)))) *
      volume (delayedChart z (cutSize T))) ≤
      law plane (pending z t ∩ promised z T) :=
  (delayed_start z ht hT).trans (measure_mono_ae (delayed_subset z ht hT))

def delayedFloor (t : ℝ) := exp (-1) * exp (-(9*π*(t+6))) * (9/2) *
  fixedScale.toReal * Pocket.factor false / 48

theorem delayedFloor_pos (t) : 0 < delayedFloor t := by
  have hfix := ENNReal.toReal_pos Pocket.scale_pos.ne' Pocket.scale_fin
  have := factor_pos false
  unfold delayedFloor
  positivity

theorem delayed_mass (z) (ht : 0 ≤ t) (hT : t+6 ≤ T) :
    delayedFloor t / √T ≤ (law plane).real (delayedEvent z t T) := by
  have hh := cut_bounds (show 1 ≤ T by linarith)
  have hv := (jacobian_volume (chart_meas z false (cutSize T))
    (fun _ ha => chart_valid hh.2 ha)).1
  rw [chart_mass z false hh,show power false = 1 from rfl,pow_one] at hv
  have he := ENNReal.toReal_mono (measure_ne_top _ _)
    (le_trans (mul_le_mul_right (mul_le_mul_right hv _) _) (delayed_start z ht hT))
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le,
    ENNReal.toReal_ofReal (mul_nonneg (factor_pos false).le hh.1.le),
    ENNReal.toReal_ofReal (show (0:ℝ) ≤ 9/2 by norm_num)] at he
  refine le_trans (le_of_eq ?_) he
  unfold delayedFloor cutSize
  ring

theorem delayed_lower (z) (ht : 0 ≤ t) (hT : t+6 ≤ T) :
    delayedFloor t / √T ≤ (law plane).real (pending z t ∩ promised z T) :=
  (delayed_mass z ht hT).trans (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono_ae (delayed_subset z ht hT)))

end RsaFormal.ForceFront.DiskDecision
