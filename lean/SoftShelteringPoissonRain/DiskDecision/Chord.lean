import SoftShelteringPoissonRain.DiskDecision.Reduction

/-! # Exact shared-chord identities and the third-intersection obstruction -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {p q a b c : Point} {r s : ℝ}

theorem chord_altitude (p a b : Point) : altitude p a b = det (b-a) (p-a) := by
  simp only [altitude,det,Prod.fst_sub,Prod.snd_sub]; ring

theorem chord_axis (hp : euclid p a = euclid p b) :
    dot (b-a) (p-a) = euclid b a^2/2 := by
  have he := chord a b p
  rw [hp] at he
  linarith only [he]

theorem chord_norm (hp : euclid p a = euclid p b) :
    altitude p a b ^ 2 + (euclid b a ^ 2/2)^2 = euclid b a^2 * euclid p a^2 := by
  have he := dot_sq (b-a) (p-a)
  rw [chord_axis hp,len_sub,len_sub,← chord_altitude] at he
  exact (add_comm _ _).trans he

theorem chord_difference (hp : euclid p a = euclid p b) (hq : euclid q a = euclid q b) :
    |altitude p a b - altitude q a b| = euclid b a * euclid p q := by
  have he := projected_span (b-a) a p q
  rw [chord_axis hp,chord_axis hq,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add,
    ← chord_altitude,← chord_altitude,len_sub] at he
  rw [← sq_eq_sq₀ (abs_nonneg _) (mul_nonneg (euclid_nn _ _) (euclid_nn _ _)),
    sq_abs,mul_pow,he]

theorem chord_sum (hp : euclid p a = euclid p b) (hq : euclid q a = euclid q b)
    (hab : a ≠ b) :
    |altitude p a b + altitude q a b| * euclid p q =
      euclid b a * |euclid p a^2 - euclid q a^2| := by
  have hd : 0 < euclid b a := (euclid_nn _ _).lt_of_ne (Ne.symm (mt zero_iff.mp hab.symm))
  have he : (altitude p a b + altitude q a b)*(altitude p a b - altitude q a b) =
      euclid b a^2 * (euclid p a^2 - euclid q a^2) := by
    linarith only [chord_norm hp,chord_norm hq]
  have hu := congrArg abs he
  rw [abs_mul,chord_difference hp hq,abs_mul,abs_of_nonneg (sq_nonneg (euclid b a))] at hu
  exact (mul_left_cancel₀ hd.ne' (by linarith only [hu]))

theorem same_intersection (ha : euclid p a = euclid p b) (hb : euclid q a = euclid q b)
    (hpq : p ≠ q) (hs : side p q a = side p q b) : a = b := by
  have he (x) : 2*dot (q-p) (x-p) =
      euclid q p^2 + euclid p x^2 - euclid q x^2 := by
    rw [chord,euclid_sym x p,euclid_sym x q]
  have hd : dot (q-p) (a-p) = dot (q-p) (b-p) := by
    have hh := he a
    rw [ha,hb] at hh
    linarith only [hh,he b]
  have hf (x) : dot (q-p) (x-p)^2 + det (q-p) (x-p)^2 = euclid q p^2 * euclid p x^2 := by
    rw [dot_sq,len_sub,len_sub,euclid_sym x p]
  have hx := hf a
  rw [ha,hd] at hx
  have hy := add_left_cancel (hx.trans (hf b).symm)
  have hu : det (q-p) (a-p) = det (q-p) (b-p) := by
    simp only [side,decide_eq_decide] at hs
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with h|h
    · exact h
    · rcases le_or_gt 0 (det (q-p) (a-p)) with h'|h'
      · linarith [hs.mp h']
      · linarith [lt_of_not_ge (fun h'' => h'.not_ge (hs.mpr h''))]
  have ht := projected_span (q-p) p a b
  rw [hd,hu,len_sub,sub_self,sub_self] at ht
  have hm : euclid q p ≠ 0 := mt zero_iff.mp hpq.symm
  apply zero_iff.mp
  apply sq_eq_zero_iff.mp
  exact (mul_eq_zero.mp (show euclid q p^2 * euclid a b^2 = 0 by linarith)).resolve_left
    (pow_ne_zero _ hm)

theorem no_three (hpq : p ≠ q) (ha : euclid p a = euclid p b) (ha' : euclid p a = euclid p c)
    (hb : euclid q a = euclid q b) (hb' : euclid q a = euclid q c) :
    a = b ∨ a = c ∨ b = c := by
  by_cases he : side p q a = side p q b
  · exact .inl (same_intersection ha hb hpq he)
  by_cases hf : side p q a = side p q c
  · exact .inr (.inl (same_intersection ha' hb' hpq hf))
  have hg : side p q b = side p q c := by
    cases h : side p q a <;> cases h' : side p q b <;> cases h'' : side p q c <;> grind
  exact .inr (.inr (same_intersection (ha.symm.trans ha') (hb.symm.trans hb') hpq hg))

theorem circle_distance (ha : euclid p a = 1) (ha' : euclid p b = 1) (hb : euclid q a = 1)
    (hb' : euclid q b = 1) (hab : 1 ≤ euclid b a) :
    euclid p q ^ 2 ≤ 3 := by
  have h := chord_norm (ha.trans ha'.symm)
  have h' := chord_norm (hb.trans hb'.symm)
  rw [ha] at h
  rw [hb] at h'
  have he := congrArg (fun t : ℝ => t ^ 2)
    (chord_difference (ha.trans ha'.symm) (hb.trans hb'.symm))
  simp only [sq_abs,mul_pow] at he
  have hh : euclid b a^2 * euclid p q^2 ≤ euclid b a^2 * (4-euclid b a^2) := by
    linarith only [he,h,h',sq_nonneg (altitude p a b + altitude q a b)]
  have ht := (mul_le_mul_iff_right₀ (sq_pos_of_pos (zero_lt_one.trans_le hab))).mp hh
  nlinarith

end RsaFormal.ForceFront.DiskDecision
