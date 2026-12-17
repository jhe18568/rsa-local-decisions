import SoftShelteringPoissonRain.Positive.Main
import Mathlib.Probability.Moments.Variance

/-! # Any two hit indicators on the same rain, including coincident targets -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open ProbabilityTheory

def flag (A : Set Sample) := A.indicator (1 : Sample → ℝ)

def cov (A B : Set Sample) := storm.real (A ∩ B) - storm.real A * storm.real B

def read (S : Scene) (Ω C : Set Pose) (T : ℝ≥0∞) := flag (hitEvent S Ω C T)

def K (S : Scene) (Ω C D : Set Pose) (T : ℝ≥0∞) :=
  cov (hitEvent S Ω C T) (hitEvent S Ω D T)

variable {A B : Set Sample} {S : Scene} {Ω C D : Set Pose} {T : ℝ≥0∞}

theorem flag_mem (A : Set Sample) (ω) : flag A ω ∈ Icc (0:ℝ) 1 := by
  by_cases h : ω ∈ A <;> simp [flag,indicator,h]

theorem flag_meas (ha : MeasurableSet A) : Measurable (flag A) := measurable_one.indicator ha

theorem flag_L2 (ha : MeasurableSet A) : MemLp (flag A) 2 storm :=
  (memLp_const (1:ℝ)).indicator ha.nullMeasurableSet

theorem flag_int (ha : MeasurableSet A) : Integrable (flag A) storm :=
  (integrable_const (1:ℝ)).indicator ha

theorem flag_mean (ha : MeasurableSet A) : (∫ ω, flag A ω ∂storm) = storm.real A :=
  integral_indicator_one ha

theorem flag_mul (A B : Set Sample) : flag A * flag B = flag (A ∩ B) := by
  ext ω
  by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B <;> simp [ha,hb,flag,indicator]

theorem cov_eq (ha : MeasurableSet A) (hb : MeasurableSet B) :
    covariance (flag A) (flag B) storm = cov A B := by
  rw [covariance_eq_sub (flag_L2 ha) (flag_L2 hb),flag_mul,flag_mean (ha.inter hb),
    flag_mean ha,flag_mean hb]
  rfl

theorem cov_sym (A B : Set Sample) : cov A B = cov B A := by
  rw [cov,cov,inter_comm,mul_comm]

theorem cov_upper (A B : Set Sample) : cov A B ≤ 1/4 := by
  let a := storm.real (A ∩ B)
  have h₁ : a ≤ storm.real A := measureReal_mono inter_subset_left
  have h₂ : a ≤ storm.real B := measureReal_mono inter_subset_right
  have he := mul_le_mul h₁ h₂ measureReal_nonneg measureReal_nonneg
  unfold cov
  nlinarith only [he,sq_nonneg (a-1/2)]

theorem complement (hb : MeasurableSet B) (A : Set Sample) : cov A Bᶜ = -cov A B := by
  have he := measureReal_inter_add_sdiff (μ := storm) (s := A) hb
  rw [cov,cov,← Set.sdiff_eq,measureReal_compl hb,probReal_univ]
  linarith only [he]

theorem cov_quarter (A : Set Sample) (hb : MeasurableSet B) : |cov A B| ≤ 1/4 :=
  abs_le.mpr ⟨by linarith only [complement hb A,cov_upper A Bᶜ],cov_upper A B⟩

theorem hit_union (S : Scene) (Ω C D T) :
    hitEvent S Ω (C ∪ D) T = hitEvent S Ω C T ∪ hitEvent S Ω D T := by
  ext ω
  simp only [hitEvent,eventAt,mem_union,mem_ofPred_eq,or_and_right,and_or_left,exists_or]

theorem hit_mean (S : Scene) (ho : MeasurableSet Ω) (hc : MeasurableSet C) (T) :
    (∫ ω, read S Ω C T ω ∂storm) = 1-emptyProb S Ω C T := by
  rw [read,flag_mean (event_meas _ ho hc _)]
  change hitProb S Ω C T = _
  linarith only [prob_sum S ho hc T]

theorem hit_covariance (S : Scene) (ho : MeasurableSet Ω) (hc : MeasurableSet C)
    (hd : MeasurableSet D) (T) :
    covariance (read S Ω C T) (read S Ω D T) storm = K S Ω C D T :=
  cov_eq (event_meas _ ho hc _) (event_meas _ ho hd _)


theorem union_formula (S : Scene) (ho : MeasurableSet Ω) (hc : MeasurableSet C)
    (hd : MeasurableSet D) (T) :
    K S Ω C D T = emptyProb S Ω (C ∪ D) T - emptyProb S Ω C T * emptyProb S Ω D T := by
  have ha := event_meas S ho hc T
  have hb := event_meas S ho hd T
  rw [K,cov,emptyProb,emptyProb,emptyProb,hit_union,measureReal_compl (ha.union hb),
    measureReal_compl ha,measureReal_compl hb,probReal_univ]
  linarith only [measureReal_union_add_inter (μ := storm) (s := hitEvent S Ω C T) hb]

theorem diagonal (S : Scene) (ho : MeasurableSet Ω) (hc : MeasurableSet C) (T) :
    variance (read S Ω C T) storm = emptyProb S Ω C T * (1-emptyProb S Ω C T) := by
  rw [← covariance_self (X := read S Ω C T) (flag_meas (event_meas S ho hc T)).aemeasurable,
    hit_covariance S ho hc hc,union_formula S ho hc hc,union_self]
  ring

end RsaFormal.ForceFront.Fluctuation
