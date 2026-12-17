import SoftShelteringPoissonRain.DiskDecision.SignedChord

/-! # The two endpoint derivatives of signed height on the diameter locus -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


def heightNumerator (a b c : Point) := energy a c + energy b c - energy a b

theorem numerator_dot (a b c : Point) :
    heightNumerator a b c = dot (c-a) (c-b) := by
  simp [heightNumerator,energy,dot]
  ring

theorem numerator_move (a b c e : Point) (A B : ℝ) :
    heightNumerator (a+A • e) (b+B • e) c =
      heightNumerator a b c - (A * dot (c-b) e + B * dot (c-a) e) + A*B*dot e e := by
  rw [numerator_dot,numerator_dot]
  simp [dot]
  ring

theorem normal_dot (a b c : Point) :
    dot (c-b) (chordNormal a b) = orient a b c / euclid b a ∧
    dot (c-a) (chordNormal a b) = orient a b c / euclid b a := by
  simp [chordNormal,turn,orient,det,dot]
  constructor <;> ring

def raisedHeight (a b c : Point) (A B t : ℝ) :=
  let x := a+(t*A) • chordNormal a b
  let y := b+(t*B) • chordNormal a b
  signedHeight (circum x y c) x y

variable {a b c : Point}

theorem chord_differentiable {f g : ℝ → Point} (hf : DifferentiableAt ℝ f 0)
    (hg : DifferentiableAt ℝ g 0) (hh : f 0 ≠ g 0) :
    DifferentiableAt ℝ (fun t => euclid (g t) (f t)) 0 := by
  have h : DifferentiableAt ℝ (fun t => euclid (g t) (f t)^2) 0 := by
    simp_rw [euclid_sq]
    fun_prop
  have hm := h.sqrt (pow_ne_zero 2 (chord_pos hh).ne')
  simpa only [Real.sqrt_sq (euclid_nn _ _)] using hm

theorem flat_numerator (ho : orient a b c ≠ 0)
    (hh : signedHeight (circum a b c) a b = 0) : heightNumerator a b c = 0 := by
  have hn : a ≠ b := by rintro rfl; exact ho (by simp [orient,det])
  have hz : dot (c-midway a b) (chordNormal a b) ≠ 0 := by
    rw [third_projection]; exact div_ne_zero ho (chord_pos hn).ne'
  rw [signed_formula ho,mid_difference,div_eq_zero_iff] at hh
  exact hh.resolve_right (mul_ne_zero (by norm_num) hz)

/-- Both endpoints move in the original unit normal direction, at
arbitrary signed speeds A and B. The normal is recomputed after moving. -/
theorem normal_derivative (ho : orient a b c ≠ 0)
    (hh : signedHeight (circum a b c) a b = 0) (A B : ℝ) :
    HasDerivAt (raisedHeight a b c A B) (-(A+B)/2) 0 := by
  let e := chordNormal a b
  let x := fun t : ℝ => a+(t*A) • e
  let y := fun t : ℝ => b+(t*B) • e
  let f := fun t => energy (x t) (y t) / orient (x t) (y t) c / euclid (y t) (x t)
  let g := fun t => heightNumerator (x t) (y t) c
  have hx : x 0 = a := by simp [x]
  have hy : y 0 = b := by simp [y]
  have hn : a ≠ b := by rintro rfl; exact ho (by simp [orient,det])
  have hd := (chord_pos hn).ne'
  have h₁ : DifferentiableAt ℝ x 0 := by unfold x; fun_prop
  have h₂ : DifferentiableAt ℝ y 0 := by unfold y; fun_prop
  have hf : DifferentiableAt ℝ f 0 := by
    have h₃ : DifferentiableAt ℝ (fun t => energy (x t) (y t)) 0 := by unfold energy; fun_prop
    have h₄ : DifferentiableAt ℝ (fun t => orient (x t) (y t) c) 0 := by
      unfold orient det; fun_prop
    exact (h₃.div h₄ (by rwa [hx,hy])).div (chord_differentiable h₁ h₂ (by rwa [hx,hy]))
      (by rwa [hx,hy])
  let d := orient a b c / euclid b a
  have hg : HasDerivAt g (-(A+B)*d) 0 := by
    have he : g = fun t => heightNumerator a b c -
        (t*A*d+t*B*d) + t*A*(t*B)*dot e e := by
      funext t
      unfold g x y e d
      rw [numerator_move,(normal_dot a b c).1,(normal_dot a b c).2]
    rw [he]
    have hu := hasDerivAt_id' (0:ℝ)
    have ha := hu.mul_const A
    have hb := hu.mul_const B
    convert (((ha.mul_const d).fun_add (hb.mul_const d)).const_sub
      (heightNumerator a b c)).fun_add ((ha.fun_mul hb).mul_const (dot e e)) using 1
    ring
  have he : raisedHeight a b c A B = fun t => f t*g t := by
    funext t
    change altitude (circum (x t) (y t) c) (x t) (y t) / euclid (y t) (x t) = _
    rw [altitude_formula]
    unfold f g heightNumerator
    ring
  rw [he]
  convert hf.hasDerivAt.fun_mul hg using 1
  have h₀ : g 0 = 0 := by unfold g; rw [hx,hy]; exact flat_numerator ho hh
  rw [h₀,mul_zero,zero_add]
  unfold f d
  rw [hx,hy,energy_sq,euclid_sym a b]
  field_simp

theorem endpoint_derivatives (ho : orient a b c ≠ 0)
    (hh : signedHeight (circum a b c) a b = 0) :
    HasDerivAt (raisedHeight a b c 1 0) (-(1:ℝ)/2) 0 ∧
    HasDerivAt (raisedHeight a b c 0 1) (-(1:ℝ)/2) 0 := by
  simpa only [add_zero,zero_add] using
    And.intro (normal_derivative ho hh 1 0) (normal_derivative ho hh 0 1)

end RsaFormal.ForceFront.DiskDecision
