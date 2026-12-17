import SoftShelteringPoissonRain.Positive.Comparison

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

open Real

def birth (c : ℝ) (n : ℕ) (t : ℝ) :=
  (1 + n * exp (-(c*t))) * (1 - exp (-(c*t)))^n

theorem birth_diff (c : ℝ) (k : ℕ) (t : ℝ) :
    birth c k t - birth c (k+1) t =
      (k+1:ℝ) * exp (-(c*t))^2 * (1 - exp (-(c*t)))^k := by
  unfold birth
  rw [Nat.cast_succ,pow_succ]; ring

theorem birth_deriv (c : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (birth c (k+1))
      (c * (k+2:ℝ) * (birth c k t - birth c (k+1) t)) t := by
  have he := (((hasDerivAt_id' t).const_mul c).neg).exp
  rw [birth_diff]
  convert (((he.const_mul ((k+1:ℕ):ℝ)).const_add 1).mul
    ((he.const_sub 1).pow (k+1))) using 1
  · rfl
  simp only [Nat.cast_succ,Nat.add_sub_cancel,Pi.neg_apply,Pi.pow_apply,pow_succ]
  ring

theorem birth_limit {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    Tendsto (fun k => birth c k t) atTop (nhds 0) := by
  have he := exp_pos (-(c*t))
  have h := show 0 ≤ 1 - exp (-(c*t)) from
    sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc ht)))
  have h' : 1 - exp (-(c*t)) < 1 := by linarith
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one h h').add
    ((tendsto_pow_const_mul_const_pow_of_lt_one 1 h h').const_mul (exp (-(c*t))))
  simpa only [birth,add_mul,one_mul,pow_one,mul_assoc,mul_left_comm,mul_zero,add_zero] using hl

variable {A : ℕ → Set Pose} {u v c : ℝ}

theorem linear_path (hm : ∀ i, MeasurableSet (A i))
    (hb : ∀ i, Bornology.IsBounded (A i)) (hc : 0 ≤ c)
    (hr : ∀ i, poseMeasure.real (A i) ≤ c * (i+2:ℝ))
    (k : ℕ) (hu : 0 ≤ u) (hv : u ≤ v) :
    pathProb A k u v ≤ ENNReal.ofReal (birth c k (v-u)) := by
  have h (t) (ht : 0 ≤ t) : 0 ≤ 1 - exp (-(c*t)) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc ht)))
  have hf (i) : Continuous (birth c i) := by unfold birth; fun_prop
  refine path_bound hm hb (birth c) (fun i t => c*(i+2:ℝ)*(birth c i t - birth c (i+1) t))
    hf (fun _ => by fun_prop) (birth_deriv c) (fun _ => by simp [birth])
    (fun _ => by simp [birth]) ?_ ?_ k hu hv
  · intro i t ht
    have := h t ht
    unfold birth
    positivity
  · intro i t ht
    apply mul_le_mul_of_nonneg_right (hr i)
    rw [birth_diff]
    have := h t ht
    positivity

theorem bounded_path (hm : ∀ i, MeasurableSet (A i))
    (hb : ∀ i, Bornology.IsBounded (A i)) (hc : 0 ≤ c)
    (hr : ∀ i, poseMeasure.real (A i) ≤ c * (i+2:ℝ)) (hv : 0 ≤ v) :
    ∀ᵐ ω ∂storm, ∃ k, ¬ descends A k 0 v (raw ω) := by
  have hl := ENNReal.tendsto_ofReal (birth_limit hc (sub_nonneg.mpr hv))
  rw [ENNReal.ofReal_zero] at hl
  rw [ae_iff]
  apply le_bot_iff.mp
  refine ge_of_tendsto hl (Eventually.of_forall fun k =>
    le_trans (measure_mono ?_) (linear_path hm hb hc hr k le_rfl hv))
  exact fun _ h => by_contra fun hh => h ⟨k,hh⟩

theorem constant_path (hm : ∀ i, MeasurableSet (A i))
    (hb : ∀ i, Bornology.IsBounded (A i)) (hc : 0 ≤ c)
    (hr : ∀ i, poseMeasure.real (A i) ≤ c)
    (k : ℕ) (hu : 0 ≤ u) (hv : u ≤ v) : pathProb A k u v ≤ powerCost c k (v-u) := by
  let f := fun (i : ℕ) (t : ℝ) => (c*t)^i / i.factorial
  have hf (i) : Continuous (f i) := by unfold f; fun_prop
  have hn (i) (t) (ht : 0 ≤ t) : 0 ≤ f i t := by unfold f; positivity
  refine path_bound hm hb f (fun i t => c * f i t) hf (fun _ => by fun_prop)
    ?_ (fun i => by simp [f]) (fun t => by simp [f]) hn ?_ k hu hv
  · intro i t
    have h := (((hasDerivAt_id' t).const_mul c).pow (i+1)).div_const
      ((i+1).factorial:ℝ)
    unfold f
    convert h using 1
    simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Nat.add_sub_cancel]
    field_simp
  · intro i t ht
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ (hn (i+1) t ht)) measureReal_nonneg).trans
      (mul_le_mul_of_nonneg_right (hr i) (hn i t ht))

end RsaFormal.ForceFront.Positive
