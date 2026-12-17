import SoftShelteringPoissonRain.DiskDecision.Residual

/-! # Both parts of the undecided mass have a universal inverse-time floor -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {T : ℝ}

theorem balanced_chances (z : Point) (ht : 0 ≤ T) :
    (law plane).real (balanced z T) / 576 ≤
      (law plane).real (pending z T ∩ finalHit z) ∧
    (law plane).real (balanced z T) / 576 ≤
      (law plane).real (pending z T \ finalHit z) := by
  have ho := information_order z T
  have hm := ho.2.1 _ (ho.1 _ (balanced_meas z T))
  have hb := ho.2.2 _ hm
  have hi : IntegrableOn (forecast z T) (balanced z T) (law plane) := by
    refine (Integrable.of_bound ((forecast_adapted z T).mono
      (ho.1.trans (ho.2.1.trans ho.2.2)) le_rfl).aestronglyMeasurable 1
        (Eventually.of_forall fun ω => ?_)).integrableOn
    rw [Real.norm_eq_abs,abs_of_nonneg (forecast_bounds z T ω).1]
    exact (forecast_bounds z T ω).2
  have h₁ := setIntegral_mono_on (f := fun _ => (1/576:ℝ))
    (integrable_const _).integrableOn hi hb (fun _ h => h.1)
  have h₂ := setIntegral_mono_on (g := fun _ => (1-1/576:ℝ)) hi
    (integrable_const _).integrableOn hb (fun _ h => h.2)
  rw [history_final z ht hm,setIntegral_const,smul_eq_mul] at h₁ h₂
  have hu : balanced z T ≤ᵐ[law plane] pending z T :=
    (uncertain_ae z ht).mono fun ω he h => he ▸ balanced_sub z T h
  have hh : balanced z T ∩ finalHit z ≤ᵐ[law plane] pending z T ∩ finalHit z :=
    hu.mono fun _ h hh => ⟨h hh.1,hh.2⟩
  have hl : balanced z T \ finalHit z ≤ᵐ[law plane] pending z T \ finalHit z :=
    hu.mono fun _ h hh => ⟨h hh.1,hh.2⟩
  constructor
  · refine le_trans ?_ (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hh))
    rw [div_eq_mul_one_div]
    exact h₁
  · refine le_trans ?_ (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hl))
    change _ ≤ (law plane).real (balanced z T \ finalHit z)
    linarith only [h₂,measureReal_inter_add_sdiff (μ := law plane) (s := balanced z T)
      (finalHit_meas z)]

/-- This constant does not depend on the time chosen to certify early promises. -/
def residualFloor := bandConstant 1 / 576

theorem residualFloor_pos : 0 < residualFloor :=
  div_pos (bandConstant_pos zero_lt_one) (by norm_num)

/-- Each remainder is bounded below separately. Their sum is exactly
the tail of the first decision clock. -/
theorem two_remainders (z : Point) (hT : 1 ≤ T) :
    residualFloor / T ≤ deficit z T - (law plane).real (promised z T) ∧
    residualFloor / T ≤ (law plane).real (liveAt z T) - deficit z T ∧
    (law plane).real (liveAt z T) - (law plane).real (promised z T) =
      (law plane).real {ω | ENNReal.ofReal T < decisionAt z ω} := by
  have ht := zero_le_one.trans hT
  have hh : residualFloor / T ≤ (law plane).real (balanced z T) / 576 := by
    rw [residualFloor,div_right_comm]
    exact div_le_div_of_nonneg_right (balanced_tail z zero_lt_one hT hT).1 (by norm_num)
  obtain ⟨ha,hb⟩ := balanced_chances z ht
  rw [(residuals z ht).1,(residuals z ht).2,live_mass,add_sub_cancel_left,
    measureReal_congr (decision_event z ht)]
  exact ⟨hh.trans ha,hh.trans hb,rfl⟩

/-- Uniform in the point. Only the first constant depends on the early cut. -/
theorem early_current {t₀ : ℝ} (ht : 0 < t₀) :
    ∃ c > 0, ∀ z : Point, ∀ T : ℝ, max 1 t₀ ≤ T →
      c / √T ≤ (law plane).real (joint z t₀ T) ∧
      (law plane).real (joint z t₀ T) ≤ (law plane).real (promised z T) ∧
      (law plane).real (promised z T) + residualFloor / T ≤ deficit z T ∧
      deficit z T + residualFloor / T ≤ (law plane).real (liveAt z T) := by
  refine ⟨constant t₀ false,constant_pos ht false,fun z T hT => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hT
  obtain ⟨h₃,h₄,_⟩ := two_remainders z h₁
  exact ⟨guaranteed_tail z ht h₂ h₁,ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono_ae (preserved ht.le h₂ z)),by linarith only [h₃],by linarith only [h₄]⟩

end RsaFormal.ForceFront.DiskDecision
