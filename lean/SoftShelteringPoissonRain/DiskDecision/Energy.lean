import SoftShelteringPoissonRain.DiskDecision.Gradient

/-! # Half squared distances and exact circumcenter coordinates -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

def energy (a b : Point) := (1/2:ℝ)*((a.1-b.1)^2+(a.2-b.2)^2)

def orient (a b c : Point) := det (b-a) (c-a)

def circum (a b c : Point) :=
  a + (orient a b c)⁻¹ • (energy a c • turn (b-a) - energy a b • turn (c-a))

theorem energy_sq (a b) : energy a b = euclid a b^2/2 := by rw [euclid_sq,energy]; ring

theorem energy_sym (a b) : energy a b = energy b a := by
  rw [energy_sq,energy_sq,euclid_sym]

theorem solve_axes (u v w : Point) :
    dot v w • turn u - dot u w • turn v = det u v • w := by
  ext <;> simp [dot,turn,det] <;> ring

variable {p a b c : Point}

theorem circle_orient (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hp : euclid p a = euclid p b) (hq : euclid p a = euclid p c) :
    orient a b c ≠ 0 := by
  intro hn
  have h := solve_axes (b-a) (c-a) (p-a)
  rw [chord_axis hp,chord_axis hq,show det (b-a) (c-a) = 0 from hn,zero_smul,sub_eq_zero] at h
  have he (v : Point) : len (turn v) = len v := by
    rw [← sq_eq_sq₀ (len_nn _) (len_nn _),len_sq,len_sq]; simp [dot,turn]; ring
  have hd := congrArg len h
  rw [len_smul,len_smul,he,he,len_sub,len_sub,abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)] at hd
  have ha : euclid b a ≠ 0 := mt zero_iff.mp hab.symm
  have hb : euclid c a ≠ 0 := mt zero_iff.mp hac.symm
  have ht : euclid c a = euclid b a := by
    apply mul_left_cancel₀ (mul_ne_zero ha hb)
    linarith only [hd]
  rw [ht] at h
  have hh := smul_right_injective _ (div_ne_zero (pow_ne_zero 2 ha) (by norm_num : (2:ℝ) ≠ 0)) h
  have h₁ := congrArg Prod.fst hh
  have h₂ := congrArg Prod.snd hh
  apply hbc
  ext <;> simp [turn] at h₁ h₂ ⊢ <;> linarith

theorem circum_eq (h : orient a b c ≠ 0)
    (hp : euclid p a = euclid p b) (hq : euclid p a = euclid p c) :
    circum a b c = p := by
  have he := solve_axes (b-a) (c-a) (p-a)
  rw [chord_axis hp,chord_axis hq] at he
  rw [circum,energy_sq,energy_sq,euclid_sym a c,euclid_sym a b,he,
    show det (b-a) (c-a) = orient a b c by rfl,inv_smul_smul₀ h,add_sub_cancel]

theorem axes_eq (h : orient a b c ≠ 0) :
    dot (b-a) (circum a b c-a) = energy a b ∧
    dot (c-a) (circum a b c-a) = energy a c := by
  have hs (u v) (t : ℝ) : dot u (t • v) = t*dot u v := by simp [dot]; ring
  have ht (u v) : dot u (turn v) = det v u := by simp [dot,det,turn]; ring
  have hn (u) : det u u = 0 := by unfold det; ring
  have hd : det (c-a) (b-a) = -orient a b c := by unfold det orient; simp [det]; ring
  simp only [circum,add_sub_cancel_left,hs,dot_sub_right,ht,hn,hd,
    show det (b-a) (c-a) = orient a b c from rfl]
  constructor <;> field_simp <;> ring

theorem circum_radii (h : orient a b c ≠ 0) :
    euclid (circum a b c) a = euclid (circum a b c) b ∧
    euclid (circum a b c) a = euclid (circum a b c) c := by
  obtain ⟨hu,hv⟩ := axes_eq h
  rw [energy_sq,euclid_sym a b] at hu
  rw [energy_sq,euclid_sym a c] at hv
  constructor
  · rw [← sq_eq_sq₀ (euclid_nn _ _) (euclid_nn _ _)]
    linarith only [hu,chord a b (circum a b c)]
  · rw [← sq_eq_sq₀ (euclid_nn _ _) (euclid_nn _ _)]
    linarith only [hv,chord a c (circum a b c)]

theorem altitude_formula (a b c : Point) :
    altitude (circum a b c) a b =
      energy a b / orient a b c * (energy a c + energy b c - energy a b) := by
  have he : det (b-a) (energy a c • turn (b-a) - energy a b • turn (c-a)) =
      energy a b * (energy a c + energy b c - energy a b) := by
    simp [det,turn,energy]; ring
  have hs (u v) (t : ℝ) : det u (t • v) = t * det u v := by simp [det]; ring
  rw [chord_altitude,circum,add_sub_cancel_left,hs,he]
  ring

end RsaFormal.ForceFront.DiskDecision
