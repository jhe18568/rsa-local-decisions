import SoftShelteringPoissonRain.Rods.Stopping

/-! # The exact decision-time tail and the successful-coverage rate -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

open Pocket (arrivals)
variable {a b c d t : ℝ}

theorem overlap (hac : a ≤ c) (hcb : c < b) (hbd : b ≤ d) (t : ℝ) :
    emptyAt a b t ∩ emptyAt c d t = emptyAt a d t := by
  ext ω
  constructor
  · intro h p hp hx
    by_cases he : coord p < b
    · exact h.1 p hp ⟨hx.1,he⟩
    · exact h.2 p hp ⟨hcb.trans_le (not_lt.mp he),hx.2⟩
  · exact fun h => ⟨fun p hp hx => h p hp ⟨hx.1,hx.2.trans_le hbd⟩,
      fun p hp hx => h p hp ⟨hac.trans_lt hx.1,hx.2⟩⟩

theorem two_windows (z t : ℝ) (ht : 0 ≤ t) :
    {ω | ENNReal.ofReal t < decisionAt z ω} =ᵐ[storm]
      emptyAt (z-2) z t ∪ emptyAt (z-1) (z+1) t := by
  filter_upwards [decision_rule z,observed_cut t] with ω h hc
  apply propext
  rw [(h t ht).1,hc,raw_cut]
  rfl

def survival (t : ℝ) := (2-exp (-t))*F t

@[fun_prop] theorem survival_cont : Continuous survival := by unfold survival; fun_prop

theorem decision_tail (z : ℝ) (ht : 0 ≤ t) :
    storm.real {ω | ENNReal.ofReal t < decisionAt z ω} = (2-exp (-t))*F t := by
  rw [measureReal_congr (two_windows z t ht)]
  have hm := measureReal_union_add_inter (μ := storm) (s := emptyAt (z-2) z t)
    (empty_meas (z-1) (z+1) t)
  rw [overlap (by linarith) (by linarith) (by linarith)] at hm
  have he₁ : Q (z-2) z t = F t := by
    simpa using width_two (z-2) ht
  have he₂ : Q (z-1) (z+1) t = F t := by
    rw [show z+1 = z-1+2 by ring]
    exact width_two _ ht
  have he₃ : Q (z-2) (z+1) t = exp (-t)*F t := by
    rw [void_law (by linarith) ht,show z+1-(z-2)-2 = 1 by ring,one_mul]
  unfold Q at *
  linarith only [he₁,he₂,he₃,hm]

def fraction (z t : ℝ) := storm.real {ω | hit z (raw (arrivals t ω))}

def theta (z : ℝ) := storm.real (terminal z)

theorem hit_probability (z t) : fraction z t = 1-Q (z-1) z t := by
  have he : {ω | hit z (raw (arrivals t ω))} =ᵐ[storm] (emptyAt (z-1) z t)ᶜ := by
    filter_upwards [observed_cut t] with ω h
    rw [show (raw (arrivals t ω)) = _ from h,raw_cut]
    rfl
  rw [fraction,measureReal_congr he,measureReal_compl (empty_meas _ _ _),probReal_univ]
  rfl

theorem success_rate (z : ℝ) (ht : 0 ≤ t) : intensityAt (z-1) z t = F t := by
  have he : (∫ x in z-1..z, Q (left (z-1) x) (right z x) t) = ∫ _ in z-1..z, F t := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (sub_one_lt z).le] at hx
    dsimp only [left,right]
    rw [min_eq_right (by linarith [hx.2]),max_eq_right (by linarith [hx.1]),
      show x+1 = x-1+2 by ring,width_two _ ht]
  rw [intensity_interval (sub_one_lt z).le,he,intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem coverage (z : ℝ) (ht : 0 ≤ t) : fraction z t = ∫ s in (0:ℝ)..t, F s := by
  rw [hit_probability,compensation _ _ ht]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  exact success_rate z hs.1

end RsaFormal.ForceFront.Rods
