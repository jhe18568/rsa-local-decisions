import SoftShelteringPoissonRain.Rods.Process

/-! # First decisions and actual hits or exhaustion for wall-free unit rods -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

open Pocket (arrivals)

theorem true_mean (z : ℝ) :
    Integrable (fun ω => (decisionAt z ω).toReal) storm ∧
    (∫ ω, (decisionAt z ω).toReal ∂storm) = 3/2 * theta z := by
  refine ⟨integrable_toReal_of_lintegral_ne_top (decision_meas z).aemeasurable
    (by rw [decision_mean]; exact ENNReal.ofReal_ne_top),?_⟩
  rw [integral_toReal (decision_meas z).aemeasurable (decision_finite z),decision_mean,
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (show 0 ≤ theta z from measureReal_nonneg))]

theorem old_later (z : ℝ) {t : ℝ} (ht : 0 < t) :
    storm.real {ω | ENNReal.ofReal t < decisionAt z ω} <
    storm.real {ω | ENNReal.ofReal t < oldClock z ω} := by
  rw [decision_tail z ht.le,old_tail z ht.le]
  exact mul_lt_mul_of_pos_right (by linarith [add_one_lt_exp (neg_ne_zero.mpr ht.ne')]) (F_pos _)

theorem paths (z : ℝ) :
    ∀ᵐ ω ∂storm, decisionAt z ω < ⊤ ∧ decisionAt z ω ≤ oldClock z ω ∧
      IsLeast {t : ℝ | 0 ≤ t ∧
        (lower z (raw (arrivals t ω)) ↔ upper z (raw (arrivals t ω)))} (decisionAt z ω).toReal ∧
      ∀ t : ℝ, 0 ≤ t →
        (ENNReal.ofReal t < decisionAt z ω ↔ undecided z (raw (arrivals t ω))) ∧
        (ENNReal.ofReal t < oldClock z ω ↔ 0 < volume (remaining z (raw (arrivals t ω)))) := by
  filter_upwards [good,clean_ae z,decision_rule z,first_meeting z,decision_finite z]
    with ω h hc hd hm hf
  have hs (t : ℝ) : raw (arrivals t ω) ⊆ raw ω :=
    (raw_cut _ _).subset.trans inter_subset_left
  refine ⟨hf,?_,hm,fun t ht => ⟨(hd t ht).1,(old_path h z ht).trans
    (active_iff_volume (h.sub (hs t)))⟩⟩
  by_contra! hlt
  have hn := (hlt.trans hf).ne
  have ht := (hd _ ENNReal.toReal_nonneg).1.mp
    (show ENNReal.ofReal (oldClock z ω).toReal < decisionAt z ω by
      rwa [ENNReal.ofReal_toReal hn])
  have he := (old_path h z ENNReal.toReal_nonneg).mpr
    (undecided_active (h.sub (hs _)) (hc.sub (hs _)) ht)
  rw [ENNReal.ofReal_toReal hn] at he
  exact lt_irrefl _ he

theorem rod_wait (z : ℝ) :
    IsStoppingTime filtration.rightCont (decisionAt z) ∧
    (∀ t : ℝ, 0 ≤ t →
      ({ω | ENNReal.ofReal t < decisionAt z ω} =ᵐ[storm]
        {ω | storm[(terminal z).indicator (1 : Sample → ℝ) | history t] ω ∈ Ioo (0:ℝ) 1}) ∧
      storm.real {ω | ENNReal.ofReal t < decisionAt z ω} = (2-exp (-t))*F t ∧
      storm.real {ω | ENNReal.ofReal t < oldClock z ω} = (1+t)*F t ∧
      fraction z t = ∫ s in (0:ℝ)..t, F s) ∧
    theta z = (∫ t in Ioi (0:ℝ), F t) ∧
    (∫⁻ ω, decisionAt z ω ∂storm) = ENNReal.ofReal (3/2*theta z) ∧
    Integrable (fun ω => (decisionAt z ω).toReal) storm ∧
    (∫ ω, (decisionAt z ω).toReal ∂storm) = 3/2*theta z :=
  ⟨decision_stopping z,fun _ ht =>
    ⟨both_fates z ht,decision_tail z ht,old_tail z ht,coverage z ht⟩,
    theta_integral z,decision_mean z,true_mean z⟩

end RsaFormal.ForceFront.Rods
