import SoftShelteringPoissonRain.Pocket.GuardBlock

/-! # The exact Jacobian and uniform bounds up to the closed faces of the box -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {a : Box}

theorem center_sines (a : Box) :
    (centerMatrix a).det =
      sin (alpha a 1-alpha a 0) + sin (alpha a 2-alpha a 1) + sin (alpha a 0-alpha a 2) := by
  simp [Matrix.det_fin_three,centerMatrix,sin_sub]
  ring

theorem cyclic_sine (ha : ∀ i, |offset a i| ≤ 1/100) (i j : Fin 3)
    (h : sin (direction j-direction i) = √3/2) :
    5/6 < sin (alpha a j-alpha a i) := by
  have hh := abs_sin_sub_sin_le (alpha a j-alpha a i) (direction j-direction i)
  rw [h,show alpha a j-alpha a i-(direction j-direction i) = offset a j-offset a i by
    unfold alpha; ring] at hh
  have hl := (abs_le.mp (hh.trans ((abs_sub _ _).trans (add_le_add (ha j) (ha i))))).1
  have hs : 433/250 < √3 := (lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith

theorem center_bounds (ha : ∀ i, |offset a i| ≤ 1/100) :
    (centerMatrix a).det ∈ Ioc (5/2:ℝ) 3 := by
  have hh : sin (2*π/3) = √3/2 := by
    rw [show 2*π/3 = π-π/3 by ring,sin_pi_sub,sin_pi_div_three]
  have h₁ := cyclic_sine ha 0 1 (by norm_num [direction]; exact hh)
  have h₂ := cyclic_sine ha 1 2 (by
    rw [show direction 2 - direction 1 = 2*π/3 by norm_num [direction]; ring]
    exact hh)
  have h₃ := cyclic_sine ha 2 0 (by
    rw [← sin_add_two_pi,show direction 0 - direction 2 + 2*π = 2*π/3 by norm_num [direction]; ring]
    exact hh)
  rw [center_sines]
  constructor
  · linarith
  · linarith [sin_le_one (alpha a 1-alpha a 0),sin_le_one (alpha a 2-alpha a 1),
      sin_le_one (alpha a 0-alpha a 2)]

/-- The outer angles are unrestricted in this calculation. The
one-sided limit at zero aperture is also covered. -/
theorem closed_jacobian (hs : gap a ∈ Icc 0 (1/48:ℝ))
    (ha : ∀ i, |offset a i| ≤ 1/100) (hb : ∀ i, |(a (outer i)).1| ≤ 1/100) :
    |(fderiv ℝ layout a).det| =
      (1+gap a)^3 * (∏ i, guardRad a i) * (centerMatrix a).det ∧
    |(fderiv ℝ layout a).det| ∈ Ioo (9/2:ℝ) 7 := by
  have hr : 1 ≤ 1+gap a ∧ 1+gap a ≤ 49/48 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hg (i) : 31/25 ≤ guardRad a i ∧ guardRad a i ≤ 63/50 := by
    unfold guardRad
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hb i)
    constructor <;> linarith
  obtain ⟨hd,hd'⟩ := center_bounds ha
  have hp := zero_lt_one.trans_le hr.1
  have h₀ := lt_of_lt_of_le (by norm_num : (0:ℝ) < 31/25) (hg 0).1
  have h₁ := lt_of_lt_of_le (by norm_num : (0:ℝ) < 31/25) (hg 1).1
  have h₂ := lt_of_lt_of_le (by norm_num : (0:ℝ) < 31/25) (hg 2).1
  have h₃ := (by norm_num : (0:ℝ) < 5/2).trans hd
  rw [aligned_jacobian,Fin.prod_univ_three,abs_of_pos (by positivity)]
  refine ⟨rfl,lt_of_lt_of_le (b := 1^3 * (31/25 * (31/25) * (31/25)) * (5/2:ℝ))
    (by norm_num) ?_,lt_of_le_of_lt (b := (49/48)^3 * (63/50 * (63/50) * (63/50)) * (3:ℝ))
      ?_ (by norm_num)⟩
  · gcongr
    · exact hr.1
    · exact (hg 0).1
    · exact (hg 1).1
    · exact (hg 2).1
  · gcongr
    · exact hr.2
    · exact (hg 0).2
    · exact (hg 1).2
    · exact (hg 2).2

theorem chart_jacobian (h : Valid a) :
    |(fderiv ℝ layout a).det| =
      (1+gap a)^3 * (∏ i, guardRad a i) * (centerMatrix a).det ∧
    |(fderiv ℝ layout a).det| ∈ Ioo (9/2:ℝ) 7 :=
  closed_jacobian ⟨h.small.1.le,h.small.2.le⟩ h.tilt h.radius

end RsaFormal.ForceFront.Pocket
