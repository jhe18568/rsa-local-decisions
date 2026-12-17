import SoftShelteringPoissonRain.Positive.Disks.Moving

/-! # Time gain of one earlier shielding disk in the positive branch -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

open Real

theorem noArrival_add (a b s) : noArrival a s * noArrival b s = noArrival (a+b) s := by
  rw [noArrival,noArrival,noArrival,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  congr 2
  ring

theorem noArrival_split (a s t) : noArrival a t = noArrival a s * noArrival a (t-s) := by
  rw [noArrival,noArrival,noArrival,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  congr 2
  ring

theorem no_gain {s t : ℝ} {Q : Task} {D : Set Pose} (ha : Q.A = deadline D t) (ht : t ≤ s)
    (hp : Q.plain) (S : Scene) (q : Pose) : Q.weight S {(q,s)} = Q.weight S ∅ := by
  have h (p) (h : p ∈ Q.A) : ¬stops S {(q,s)} p := by
    rintro _he
    obtain ⟨_,rfl,h₁,_⟩ := _he
    exact (show p.2 < t from (ha.subset h).2).not_ge (ht.trans h₁)
  have he : Q.forbidden S {(q,s)} = Q.forbidden S ∅ := by
    ext p; simp only [Task.forbidden,mem_ofPred_eq]
    exact and_congr_right fun hp => iff_of_true (h p hp) (by simp [stops])
  rw [Task.weight,Task.weight,ite_eq_left (show Q.asks {(q,s)} from .inl hp),
    ite_eq_left (show Q.asks ∅ from .inl hp),Task.price,Task.price,he]

namespace Round
open Disk
variable {S : Scene} {z : Point} {p q : Pose} {s t : ℝ}

def effect (p q : Pose) (s t : ℝ) :=
  spread (U p q) (π - lens p q) s t - spread (U p q) π s t

theorem empty_guard (h : S.K = K) (hp : p ∈ ball z (1/2)) (ht : 0 < t) :
    (guard S z p t).weight S ∅ = noArrival π t := by
  rw [empty_by (Q := guard S z p t) trivial ht.le (guard_region h hp t).2.2
    ((ball_mass _ zero_le_one).trans_ne ENNReal.ofReal_ne_top),ball_real _ zero_le_one,one_pow,mul_one]

theorem second_charge (h : S.K = K) (hp : p ∈ ball z (1/2)) (q : Pose)
    (ht : 0 < t) (hs : 0 < s) :
    let Q := guard S z p t
    (Q.weight S {(q,s)} - Q.weight S ∅) * (Q.next S (singletonRow (q,s))).mass S 0 =
      effect p q s t := by
  intro Q
  have ha : Q.A = deadline (ball p.2 1) t := (guard_region h hp t).2.2
  rcases lt_or_ge s t with he|he
  · have hh := guard_rate h hp t q s
    have hf : poseMeasure Q.V ≠ ⊤ := by
      rw [show Q.V = annulus p from (guard_region h hp t).2.1]
      exact measure_ne_top_of_subset sdiff_subset (win_compact _ _).measure_lt_top.ne
    have hb : Q.Borel := guard_borel _ _ _ _
    have ht' : Q.weight S ∅ = noArrival π t := empty_guard h hp ht
    have hf' := (ball_mass p.2 zero_le_one).trans_ne ENNReal.ofReal_ne_top
    rw [phase_gain ha trivial hf' (ball_meas _ _) _ _ hs he,ball_real _ zero_le_one,one_pow,
      mul_one,lens_diff h,ht',mass_zero (Task.next_valid Q S _) (hb.next S _),
      empty_by (Q := Q.next S (singletonRow (q,s))) trivial hs.le (next_one Q S (q,s))
        (layer_finite _ hf _),ENNReal.sub_mul (c := noArrival (poseMeasure.real (Q.layer S (singletonRow (q,s)))) s)
        (fun _ _ => ENNReal.ofReal_ne_top),
      noArrival_split π s t,effect,spread,spread,ite_eq_left he,ite_eq_left he,← hh]
    unfold Q
    simp only [← noArrival_add]
    congr 1 <;> ac_rfl
  · rw [no_gain ha he trivial S,tsub_self,zero_mul]
    simp [effect,spread,he.not_gt]

theorem effect_le (p q : Pose) (s t : ℝ) (hs : s < t) :
    spread (U p q) π s t ≤ spread (U p q) (π - lens p q) s t := by
  simp only [spread,hs,ite_true]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right (sub_le_self _ ?_) (sub_nonneg.mpr hs.le))))) _
  exact measureReal_nonneg

theorem effect_integral (h : S.K = K) (hq : q ∈ annulus p) :
    (∫⁻ s, ∫⁻ t, effect p q s t ∂times ∂times) =
      ENNReal.ofReal (1 / U p q * (1 / (π - lens p q) - 1 / π)) := by
  have hu := U_pos p q
  have hb := sub_pos.mpr (lens_lt h hq)
  have hm := spread_meas (U p q) π
  have he := (spread_meas (U p q) (π - lens p q)).sub hm
  rw [← lintegral_prod (fun w : ℝ × ℝ => effect p q w.1 w.2) he.aemeasurable]
  have hf : (∫⁻ w, spread (U p q) π w.1 w.2 ∂times.prod times) ≠ ⊤ := by
    rw [lintegral_prod _ hm.aemeasurable,spread_integral hu pi_pos]
    exact ENNReal.ofReal_ne_top
  unfold effect
  rw [lintegral_sub hm hf,lintegral_prod _ hm.aemeasurable,lintegral_prod _
    (spread_meas _ _).aemeasurable,spread_integral hu pi_pos,spread_integral hu hb,
    mul_sub,ENNReal.ofReal_sub _ (by positivity)]
  refine Eventually.of_forall fun w => ?_
  by_cases h : w.1 < w.2
  · exact effect_le _ _ _ _ h
  · simp [spread,h]

end Round

end RsaFormal.ForceFront.Positive
