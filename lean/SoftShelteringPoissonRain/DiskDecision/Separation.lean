import SoftShelteringPoissonRain.DiskDecision.DelayedWait

/-! # A fixed early promise misses a positive fraction of present promises -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


local notation "P" => Measure.real (law plane)
variable {t T : ℝ}

/-- Exact split, up to null events. An unfulfilled promise present at T
was either already made at t or still undecided then. -/
theorem late_split (z) (ht : 0 ≤ t) (hT : t ≤ T) :
    promised z T =ᵐ[law plane] joint z t T ∪ (pending z t ∩ promised z T) := by
  filter_upwards [preserved ht hT z,guarantee_interval z ht,guarantee_interval z (ht.trans hT),
    decision_event z ht,material_order z] with ω hp hu hv hd ho
  apply propext
  refine ⟨fun h => ?_,fun h => h.elim hp And.right⟩
  have hw : ENNReal.ofReal T < materialTime z ω := (hv.symm ▸ h).2
  rcases lt_or_ge (ENNReal.ofReal t) (decisionAt z ω) with he | he
  · exact .inr ⟨hd ▸ he,h⟩
  · exact .inl ⟨hu ▸ (show decisionAt z ω ≤ ENNReal.ofReal t ∧
        ENNReal.ofReal t < materialTime z ω from ⟨he,(ENNReal.ofReal_le_ofReal hT).trans_lt hw⟩),
      hw.trans_le ho.2.1⟩

theorem late_mass (z) (ht : 0 ≤ t) (hT : t ≤ T) :
    P (promised z T) - P (joint z t T) = P (pending z t ∩ promised z T) := by
  have hd := (live_split z t).2.mono_left (show joint z t T ⊆ promised z t from inter_subset_left)
  rw [measureReal_congr (late_split z ht hT),measureReal_union (hd.mono_right inter_subset_left)
    ((pending_meas _ _).inter (promised_meas _ _)),add_sub_cancel_left]

theorem late_bounds (ht : 0 ≤ t) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z T, t+6 ≤ T →
      P (promised z T) - P (joint z t T) ∈ Icc (c / √T) (C / √T) := by
  obtain ⟨_,C,_,hC,h⟩ := current_bounds
  refine ⟨delayedFloor t,C,delayedFloor_pos _,hC,fun z T hT => ?_⟩
  rw [late_mass z ht (by linarith)]
  obtain ⟨_,ha,hb,hc⟩ := h z T (by linarith)
  exact ⟨delayed_lower z ht hT,(measureReal_mono inter_subset_right).trans
    (ha.trans (hb.trans hc))⟩

/-- Both the early share and its complement are bounded away from zero
for fixed t. There is no assertion of a limiting amplitude. -/
theorem early_separation (ht : 0 < t) :
    ∃ a : ℝ, 0 < a ∧ ∀ z T, t+6 ≤ T →
      P (joint z t T) / deficit z T ∈ Icc a (1-a) ∧
      P (joint z t T) / P (promised z T) ∈ Icc a (1-a) := by
  obtain ⟨C,hC,h⟩ := wait_bounds
  obtain ⟨c,hc,hl⟩ := h t ht
  obtain ⟨b,_,hb,_,hu⟩ := late_bounds ht.le
  refine ⟨min (c/C) (b/C),lt_min (div_pos hc hC) (div_pos hb hC),fun z T hT => ?_⟩
  obtain ⟨hx,hg,hd,hv,hw⟩ := hl z T (max_le (by linarith) (by linarith))
  have hs := sqrt_pos.mpr (show 0 < T by linarith)
  have hy := (hu z T hT).1
  have hp := (div_pos hc hs).trans_le hx
  have aux (y : ℝ) (h₁ : P (promised z T) ≤ y) (h₂ : y ≤ C/√T) :
      P (joint z t T) / y ∈ Icc (min (c/C) (b/C)) (1-min (c/C) (b/C)) := by
    have hpy := hp.trans_le (hg.trans h₁)
    constructor
    · exact (min_le_left _ _).trans ((div_div_div_cancel_right₀ hs.ne' c C).symm.le.trans
        (div_le_div₀ hp.le hx hpy h₂))
    · rw [le_sub_comm,one_sub_div hpy.ne']
      exact (min_le_right _ _).trans ((div_div_div_cancel_right₀ hs.ne' b C).symm.le.trans
        (div_le_div₀ (sub_nonneg.mpr (hg.trans h₁)) (hy.trans (sub_le_sub_right h₁ _)) hpy h₂))
  exact ⟨aux _ hd (hv.trans hw),aux _ le_rfl (hd.trans (hv.trans hw))⟩

end RsaFormal.ForceFront.DiskDecision
