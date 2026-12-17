import SoftShelteringPoissonRain.Positive.Latest

/-! # Comparison of path probabilities by a scalar differential inequality -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

open Real

theorem weighted_step {a u v : ℝ} {f g g' : ℝ → ℝ}
    (huv : u ≤ v) (hf : Continuous f) (hg : Continuous g) (hc : Continuous g')
    (hd : ∀ t, HasDerivAt g (g' t) t) (hz : g 0 = 0)
    (he : ∀ t ≥ 0, a * (f t - g t) ≤ g' t) :
    a * (∫ s in u..v, exp (-(a*(s-u))) * f (v-s)) ≤ g (v-u) := by
  let w := fun s => exp (-(a*(s-u)))
  let d := fun s => w s * (a * g (v-s) + g' (v-s))
  have h (s) : HasDerivAt (fun r => -(w r * g (v-r))) (d s) s := by
    have hw := ((((hasDerivAt_id' s).sub_const u).const_mul a).neg).exp
    have hv := (hd (v-s)).comp s ((hasDerivAt_id' s).const_sub v)
    convert (hw.mul hv).neg using 1
    · rfl
    simp only [d,w,Function.comp_apply,Pi.neg_apply]
    ring
  have hw : Continuous w := by unfold w; fun_prop
  have hd' : Continuous d := by unfold d; fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := u) (b := v) (fun s _ => h s) (hd'.intervalIntegrable _ _)
  simp only [sub_self,hz,mul_zero,neg_zero,zero_sub,neg_neg] at hi
  have h₀ : w u = 1 := by simp [w]
  rw [h₀,one_mul] at hi
  rw [← hi,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on huv
    ((show Continuous (fun s => a * (w s * f (v-s))) by fun_prop).intervalIntegrable _ _)
    (hd'.intervalIntegrable _ _)
  intro s hs
  have h' := he (v-s) (sub_nonneg.mpr hs.2)
  have hw' := mul_le_mul_of_nonneg_left h' (show 0 ≤ w s from (exp_pos _).le)
  change a * (w s * f (v-s)) ≤ w s * (a * g (v-s) + g' (v-s))
  linarith only [hw']

theorem real_step {a u v : ℝ} {f : ℝ → ℝ} (huv : u ≤ v)
    (hf : Continuous f) (hp : ∀ t ≥ 0, 0 ≤ f t) (ha : 0 ≤ a) :
    ENNReal.ofReal a * (∫⁻ s in Ioo u v, ENNReal.ofReal (exp (-(a*(s-u)))) *
      ENNReal.ofReal (f (v-s))) =
    ENNReal.ofReal (a * ∫ s in u..v, exp (-(a*(s-u))) * f (v-s)) := by
  have hi : Continuous (fun s => exp (-(a*(s-u))) * f (v-s)) := by fun_prop
  rw [ENNReal.ofReal_mul ha,intervalIntegral.integral_of_le huv,integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal
      (hi.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
  · simp_rw [ENNReal.ofReal_mul (exp_pos _).le]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact mul_nonneg (exp_pos _).le (hp _ (sub_nonneg.mpr hs.2.le))

theorem path_bound {A : ℕ → Set Pose} (hm : ∀ i, MeasurableSet (A i))
    (hb : ∀ i, Bornology.IsBounded (A i))
    (f g : ℕ → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i))
    (hd : ∀ i t, HasDerivAt (f (i+1)) (g i t) t) (hzero : ∀ i, f (i+1) 0 = 0)
    (hbase : ∀ t, 1 ≤ f 0 t) (hn : ∀ i t, 0 ≤ t → 0 ≤ f i t)
    (hle : ∀ i t, 0 ≤ t → poseMeasure.real (A i) * (f i t - f (i+1) t) ≤ g i t)
    (k : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    pathProb A k u v ≤ ENNReal.ofReal (f k (v-u)) := by
  induction k generalizing u with
  | zero =>
    simpa [pathProb,descends] using ENNReal.ofReal_le_ofReal (hbase (v-u))
  | succ k ih =>
    let a := poseMeasure.real (A k)
    have he : poseMeasure (A k) = ENNReal.ofReal a :=
      (ENNReal.ofReal_toReal (hb k).measure_lt_top.ne).symm
    rw [path_step hm (hb k) hu v,he]
    refine le_trans (mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo
      (g := fun s => ENNReal.ofReal (exp (-(a*(s-u)))) * ENNReal.ofReal (f k (v-s)))
      (fun s hs => mul_le_mul_right (ih (hu.trans hs.1.le) hs.2.le) _)) _) ?_
    rw [real_step hv (hf k) (hn k) measureReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (weighted_step hv (hf k) (hf _) (hg k) (hd k)
      (hzero k) (hle k))

end RsaFormal.ForceFront.Positive
