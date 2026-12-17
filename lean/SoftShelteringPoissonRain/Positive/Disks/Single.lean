import SoftShelteringPoissonRain.Positive.Tail

/-! # The first target integral, a lower bound valid also at finite age -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

open Real

def noArrival (a s : ℝ) := ENNReal.ofReal (exp (-(a*s)))

theorem noArrival_meas (a : ℝ) : Measurable (noArrival a) :=
  (show Continuous (fun s => exp (-(a*s))) by fun_prop).measurable.ennreal_ofReal

theorem exponential {a : ℝ} (ha : 0 < a) :
    (∫⁻ s, noArrival a s ∂times) = ENNReal.ofReal (1/a) := by
  unfold noArrival times
  simp_rw [← neg_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0)
    (Eventually.of_forall fun _ => (exp_pos _).le),integral_exp_mul_Ioi (neg_neg_of_pos ha)]
  simp

theorem exponential_at {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (∫⁻ s in limitTimes (ENNReal.ofReal t), noArrival a s) =
      ENNReal.ofReal ((1-exp (-(a*t)))/a) := by
  have hf : Continuous (fun s : ℝ => exp (-(a*s))) := by fun_prop
  rw [times_finite ht]
  unfold noArrival
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hf.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (Eventually.of_forall fun _ => (exp_pos _).le),
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le ht.le]
  have hd (s : ℝ) : HasDerivAt (fun x => -exp (-(a*x))/a) (exp (-(a*s))) s := by
    convert (((((hasDerivAt_id' s).const_mul a).neg).exp).neg).div_const a using 1
    simp only [Pi.neg_apply]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hf.intervalIntegrable _ _)]
  simp only [mul_zero,neg_zero,exp_zero]; congr 1; ring

variable {S : Scene} {Ω C B : Set Pose} {z : Point} {r d : ℝ} {Q : Task}

theorem empty_by (hp : Q.plain) {s : ℝ} (hs : 0 ≤ s)
    (ha : Q.A = space B ∩ earlier s) (hf : poseMeasure B ≠ ⊤) (S : Scene) :
    Q.weight S ∅ = noArrival (poseMeasure.real B) s := by
  have he : Q.forbidden S ∅ = Q.A := by ext; simp [Task.forbidden,stops]
  rw [Task.weight,ite_eq_left (show Q.asks ∅ from .inl hp),Task.price,he,ha,
    slab_volume,decay_finite (ENNReal.mul_ne_top hf ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal hs]
  rfl

theorem alone {p : Pose} (h : Setup S Ω C z r d) (t : ℝ≥0∞) (s : ℝ) (hs : 0 < s) :
    (afterFirst S Ω C t z r d (p,s)).mass S 0 =
      noArrival (poseMeasure.real (C ∪ (Ω ∩ ban S p))) s := by
  have hf : poseMeasure (C ∪ (Ω ∩ ban S p)) ≠ ⊤ := by
    rw [← first_layer S Ω C t z r d (p,s)]
    exact layer_finite S h.bounded.measure_lt_top.ne _
  refine (mass_zero (Q := afterFirst S Ω C t z r d (p,s)) (Task.next_valid _ _ _)
    ((hit_borel h.domain h.target t z r d).next S _) S).trans ?_
  exact empty_by (Q := afterFirst S Ω C t z r d (p,s)) trivial hs.le (first_test _ _ _ _ _ _ _ _) hf _

theorem single (h : Setup S Ω C z r d) (t : ℝ≥0∞) {E : ℝ}
    (he : ∀ p ∈ C, poseMeasure.real (C ∪ (Ω ∩ ban S p)) = E) :
    plus S Ω C t z r d 1 = poseMeasure.real C *
      (∫⁻ s in limitTimes t, noArrival E s).toReal := by
  have hp : (hit Ω C t z r d).mass S (0+1) =
      ∫⁻ _ in C, ∫⁻ s in limitTimes t, noArrival E s ∂volume ∂poseMeasure := by
    rw [plus_step h]
    apply setLIntegral_congr_fun h.target
    intro x hx
    apply setLIntegral_congr_fun (times_meas t)
    intro s hs
    exact (alone (p := x) h t s hs.1).trans (by rw [he x hx])
  rw [plus,hp,setLIntegral_const,mul_comm,ENNReal.toReal_mul]
  rfl

end RsaFormal.ForceFront.Positive
