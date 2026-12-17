import SoftShelteringPoissonRain.DiskDecision.Longest

/-! # Signed heights in physical length units and the common-chord identities -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


def midway (a b : Point) := (1/2:ℝ) • (a+b)
def chordNormal (a b : Point) := (euclid b a)⁻¹ • turn (b-a)
def signedHeight (p a b : Point) := altitude p a b / euclid b a

variable {a b c p q : Point}

theorem chord_pos (h : a ≠ b) : 0 < euclid b a :=
  (euclid_nn _ _).lt_of_ne (Ne.symm (mt zero_iff.mp h.symm))

theorem normal_unit (h : a ≠ b) : len (chordNormal a b) = 1 := by
  have ht (v) : len (turn v) = len v := by
    rw [← sq_eq_sq₀ (len_nn _) (len_nn _),len_sq,len_sq]
    simp only [dot,turn]; ring
  rw [chordNormal,len_smul,ht,len_sub,abs_of_pos (inv_pos.mpr (chord_pos h)),
    inv_mul_cancel₀ (chord_pos h).ne']

theorem normal_perp (a b) : dot (b-a) (chordNormal a b) = 0 := by
  simp [chordNormal,turn,dot]; ring

theorem center_projection (p a b : Point) :
    dot (p-midway a b) (chordNormal a b) = signedHeight p a b := by
  simp [midway,chordNormal,signedHeight,altitude,turn,dot,det]
  ring

theorem third_projection (a b c : Point) :
    dot (c-midway a b) (chordNormal a b) = orient a b c / euclid b a := by
  rw [center_projection,signedHeight,chord_altitude]; rfl

theorem signed_abs (h : a ≠ b) (hp : euclid p a = euclid p b) :
    |signedHeight p a b| = chordHeight p a b := by
  rw [signedHeight,abs_div,abs_of_pos (chord_pos h),det_height hp,
    mul_div_cancel_left₀ _ (chord_pos h).ne']

theorem mid_difference (a b c : Point) :
    euclid c (midway a b)^2 - euclid a (midway a b)^2 =
      energy a c + energy b c - energy a b := by
  simp only [euclid_sq,midway,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
    smul_eq_mul,energy]
  ring


theorem signed_formula (h : orient a b c ≠ 0) :
    signedHeight (circum a b c) a b =
      (euclid c (midway a b)^2-euclid a (midway a b)^2) /
        (2*dot (c-midway a b) (chordNormal a b)) := by
  have hn : a ≠ b := by rintro rfl; exact h (by simp [orient,det])
  have hd := chord_pos hn
  rw [mid_difference,third_projection,signedHeight,altitude_formula,energy_sq a b,euclid_sym a b]
  field_simp

theorem signed_difference (hab : a ≠ b)
    (hp : euclid p a = euclid p b) (hq : euclid q a = euclid q b) :
    |signedHeight p a b - signedHeight q a b| = euclid p q := by
  rw [signedHeight,signedHeight,← sub_div,abs_div,chord_difference hp hq,
    abs_of_pos (chord_pos hab),mul_div_cancel_left₀ _ (chord_pos hab).ne']

theorem signed_sum (hab : a ≠ b) (hne : p ≠ q)
    (hp : euclid p a = euclid p b) (hq : euclid q a = euclid q b) :
    |signedHeight p a b + signedHeight q a b| =
      |euclid p a^2-euclid q a^2| / euclid p q := by
  rw [signedHeight,signedHeight,← add_div,abs_div,abs_of_pos (chord_pos hab),
    div_eq_div_iff (chord_pos hab).ne' (chord_pos hne.symm).ne',chord_sum hp hq hab,mul_comm]

theorem signed_small (hab : a ≠ b) (hne : p ≠ q)
    (hp : euclid p a = euclid p b) (hq : euclid q a = euclid q b)
    (he : |euclid p a^2-euclid q a^2| ≤ euclid p q^2) :
    |signedHeight p a b| ≤ euclid p q ∧ |signedHeight q a b| ≤ euclid p q := by
  have ha := signed_sum hab hne hp hq
  have hb := signed_difference hab hp hq
  have hc : |signedHeight p a b+signedHeight q a b| ≤ euclid p q := by
    rw [ha,div_le_iff₀ (chord_pos hne.symm),← sq]
    exact he
  rw [abs_le] at hc
  have hd := abs_le.mp hb.le
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- In particular, the constant in |H_p| ≤ d can be taken to be one.
The same two labels give both heights, with the same choice of normal. -/
theorem shared_heights {X : Sky} {z : Point} {r s : ℝ} {A B : Triple} {w v : Weights}
    (hr : RegularRain (arena z) plane X) (hp : Peak z X p r A w) (hq : Peak z X q s B v)
    (hn : p ≠ q) (hd : euclid p q ≤ 1/100) :
    ∃ a b, a ∈ range A ∧ b ∈ range A ∧ a ∈ range B ∧ b ∈ range B ∧ a ≠ b ∧
      |signedHeight p a b - signedHeight q a b| = euclid p q ∧
      |signedHeight p a b + signedHeight q a b| = |r^2-s^2| / euclid p q ∧
      |signedHeight p a b| ≤ euclid p q ∧ |signedHeight q a b| ≤ euclid p q := by
  obtain ⟨i,j,hij,hi,hj⟩ := hp.two (zero_lt_one.trans hp.high)
  obtain ⟨k,_,hk⟩ := shared_anchor hr hp hq hn hd hi
  obtain ⟨l,_,hl⟩ := shared_anchor hr hp hq hn hd hj
  have hab := hp.injective.ne hij
  have h₁ := (hp.radial i).trans (hp.radial j).symm
  have h₂ : euclid q (A i) = euclid q (A j) := by rw [← hk,← hl,hq.radial,hq.radial]
  refine ⟨_,_,mem_range_self i,mem_range_self j,⟨k,hk⟩,⟨l,hl⟩,hab,
    signed_difference hab h₁ h₂,?_,signed_small hab hn h₁ h₂ ?_⟩
  · rw [signed_sum hab hn h₁ h₂,hp.radial,← hk,hq.radial]
  · rw [hp.radial,← hk,hq.radial]
    exact hp.diff_sq hq

end RsaFormal.ForceFront.DiskDecision
