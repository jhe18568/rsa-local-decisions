import SoftShelteringPoissonRain.DiskDecision.Discount

/-! # Product comparison for absolute arrival times in the same bin -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {n : ℕ} {J : Finset (Fin n)} {T : ℝ}

def timeFactor (n : ℕ) : ℝ := (2*(n+1))/baseArea

theorem timeFactor_pos (n) : 0 < timeFactor n := by
  unfold timeFactor; have := baseArea_pos; positivity

def rate (n w : ℕ) := scale w / timeFactor n

theorem rate_pos (n w) : 0 < rate n w := div_pos (scale_pos _) (timeFactor_pos _)

def stampPrice (J : Finset (Fin n)) (w : Fin n → ℕ) (T : ℝ) (i : Fin n) :=
  if i ∈ J then noArrival (rate n (w i))
  else (Ioc (0:ℝ) T).indicator (fun _ => (1 : ℝ≥0∞))

theorem stamp_meas (J : Finset (Fin n)) (w T i) : Measurable (stampPrice J w T i) := by
  unfold stampPrice
  split
  · exact noArrival_meas _
  · exact measurable_const.indicator measurableSet_Ioc

theorem stamp_on (J : Finset (Fin n)) (w : Fin n → ℕ)
    {t : Fin n → ℝ} (ht : ∀ i, 0 < t i) (hT : ∀ i ∉ J, t i ≤ T) :
    ∏ i, stampPrice J w T i (t i) =
      ENNReal.ofReal (exp (-(∑ i ∈ J, rate n (w i) * t i))) := by
  rw [← Finset.prod_mul_prod_compl J]
  have he : (∏ i ∈ Jᶜ, stampPrice J w T i (t i)) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hu := Finset.mem_compl.mp hi
    rw [stampPrice,ite_eq_right hu,indicator_of_mem (show t i ∈ Ioc (0:ℝ) T from ⟨ht i,hT i hu⟩)]
  rw [he,mul_one,← Finset.sum_neg_distrib,exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le)]
  exact Finset.prod_congr rfl fun i h => by rw [stampPrice,ite_eq_left h]; rfl

theorem paid_time (n l : ℕ) :
    (∫⁻ t, noArrival (rate n l) t ∂times) = ENNReal.ofReal (timeFactor n)*16^l := by
  have hc : scale l * 16^l = (1:ℝ) := by rw [scale,← mul_pow]; norm_num
  have he : 1 / rate n l = timeFactor n * 16^l := by
    rw [rate,div_div_eq_mul_div,one_mul,div_eq_iff (scale_pos _).ne']
    rw [mul_assoc,mul_comm (16^l),hc,mul_one]
  rw [exponential (rate_pos _ _),he,ENNReal.ofReal_mul (timeFactor_pos n).le,
    ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 16),ENNReal.ofReal_ofNat]

theorem stamp_integral (J : Finset (Fin n)) (w : Fin n → ℕ) (T : ℝ) :
    (∏ i, ∫⁻ s, stampPrice J w T i s ∂times) =
      ENNReal.ofReal (timeFactor n)^J.card * 16^(∑ i ∈ J, w i) * ENNReal.ofReal T^(Jᶜ).card := by
  rw [← Finset.prod_mul_prod_compl J]
  congr 1
  · rw [← Finset.prod_pow_eq_pow_sum,← Finset.prod_const,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i hi => by rw [stampPrice,ite_eq_left hi,paid_time]
  · rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [stampPrice,ite_eq_right (Finset.mem_compl.mp hi),lintegral_indicator measurableSet_Ioc,
      setLIntegral_const,one_mul,times,Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left Ioc_subset_Ioi_self,volume_Ioc,sub_zero]

theorem cost_comparison {z : Point} {R : ℝ} {q : RowT n} {w : Fin n → ℕ}
    (hr : ∀ j ∈ J, baseArea * scale (w j) ≤ poseMeasure.real (stage z R (coords z q) j))
    (ht : ∀ j, 0 < (q j).2) :
    (∑ j ∈ J, rate n (w j) * stamps q j) ≤ base.real (unionSlabs z R J q)/2 := by
  have hh : 0 < (2*(n+1:ℝ)) := by positivity
  apply (mul_le_mul_iff_right₀ hh).mp
  rw [Finset.mul_sum]
  have he (j) (hj : j ∈ J) : 2*(n+1:ℝ)*(rate n (w j) * stamps q j) ≤
      poseMeasure.real (stage z R (coords z q) j) * (q j).2 := by
    have hx : 2*(n+1:ℝ)*rate n (w j) = baseArea * scale (w j) := by
      rw [rate,timeFactor]
      have := baseArea_pos
      field_simp
    rw [← mul_assoc,hx]
    exact mul_le_mul_of_nonneg_right (hr j hj) (ht j).le
  refine (Finset.sum_le_sum he).trans ((total_bill ht z R J).trans ?_)
  linarith only [show 0 ≤ base.real (unionSlabs z R J q) from measureReal_nonneg]

end RsaFormal.ForceFront.DiskDecision
