import SoftShelteringPoissonRain.DiskDecision.Coordinates

/-! # The two halves of an intersection of near-contact annuli -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {h : ℝ} {x y a b : Point}

def ringAt (a : Point) (h : ℝ) := {x | euclid x a ∈ Icc 1 (1+5*h)}

def side (a b x : Point) := decide (0 ≤ det (b-a) (x-a))

theorem ring_sq (hh : h ∈ Icc (0:ℝ) 1) (hx : x ∈ ringAt a h) :
    1 ≤ euclid x a ^ 2 ∧ euclid x a ^ 2 ≤ 1+35*h := by
  have h₁ := hx.1
  have h₂ := hx.2
  exact ⟨by nlinarith,by nlinarith [hh.1,hh.2]⟩

theorem along_chord (hh : h ∈ Icc (0:ℝ) 1) (hx : x ∈ ringAt a h) (hx' : x ∈ ringAt b h)
    (hy : y ∈ ringAt a h) (hy' : y ∈ ringAt b h) :
    |dot (b-a) (x-a)-dot (b-a) (y-a)| ≤ 35*h := by
  obtain ⟨h₁,h₂⟩ := ring_sq hh hx
  obtain ⟨h₃,h₄⟩ := ring_sq hh hx'
  obtain ⟨h₅,h₆⟩ := ring_sq hh hy
  obtain ⟨h₇,h₈⟩ := ring_sq hh hy'
  rw [abs_le]
  constructor <;> linarith [chord a b x,chord a b y]

theorem transverse (hh : h ∈ Icc (0:ℝ) 1) (hab : 1 ≤ euclid b a)
    (hx : x ∈ ringAt a h) (hx' : x ∈ ringAt b h)
    (hy : y ∈ ringAt a h) (hy' : y ∈ ringAt b h) (hs : side a b x = side a b y) :
    (det (b-a) (x-a) - det (b-a) (y-a))^2 ≤ 455*h*euclid b a^2 := by
  have hD : euclid b a ≤ euclid b a^2 := by nlinarith
  have h₁ := along_chord hh hx hx' hy hy'
  have ht {w} (hw : w ∈ ringAt a h) :
      |dot (b-a) (w-a)| ≤ 6*euclid b a^2 := by
    refine (dot_bound _ _).trans ?_
    rw [len_sub,len_sub]
    nlinarith [mul_le_mul_of_nonneg_left (show euclid w a ≤ 6 by linarith [hw.2,hh.2])
      (euclid_nn b a)]
  have h₂ : |dot (b-a) (x-a)+dot (b-a) (y-a)| ≤ 12*euclid b a^2 := by
    linarith [abs_add_le (dot (b-a) (x-a)) (dot (b-a) (y-a)),ht hx,ht hy]
  have hd := mul_le_mul h₁ h₂ (abs_nonneg _) (by linarith [hh.1])
  rw [← abs_mul,show ∀ u v : ℝ, (u-v)*(u+v) = u^2-v^2 by intros; ring,abs_le] at hd
  have hc := dot_sq (b-a) (x-a)
  have hc' := dot_sq (b-a) (y-a)
  rw [len_sub,len_sub] at hc hc'
  obtain ⟨h₃,h₄⟩ := ring_sq hh hx
  obtain ⟨h₅,h₆⟩ := ring_sq hh hy
  have hl := mul_le_mul_of_nonneg_left (show euclid x a^2 - euclid y a^2 ≤ 35*h by linarith)
    (sq_nonneg (euclid b a))
  have hu := mul_le_mul_of_nonneg_left (show euclid y a^2 - euclid x a^2 ≤ 35*h by linarith)
    (sq_nonneg (euclid b a))
  have hn : 0 ≤ det (b-a) (x-a) * det (b-a) (y-a) := by
    simp only [side,decide_eq_decide] at hs
    rcases le_or_gt 0 (det (b-a) (x-a)) with h|h
    · exact mul_nonneg h (hs.mp h)
    · exact mul_nonneg_of_nonpos_of_nonpos h.le (le_of_not_ge fun hy => h.not_ge (hs.mpr hy))
  rcases le_total (det (b-a) (x-a)^2) (det (b-a) (y-a)^2) with he|he
  · have hl' := mul_le_mul_of_nonneg_left (sq_le_sq.mp he) (abs_nonneg (det (b-a) (x-a)))
    rw [← sq,sq_abs,← abs_mul,abs_of_nonneg hn] at hl'
    linarith only [hl',hc,hc',hu,hd.2]
  · have hl' := mul_le_mul_of_nonneg_right (sq_le_sq.mp he) (abs_nonneg (det (b-a) (y-a)))
    rw [← sq,sq_abs,← abs_mul,abs_of_nonneg hn] at hl'
    linarith only [hl',hc,hc',hl,hd.1]

theorem lens_diameter (hh : h ∈ Icc (0:ℝ) 1) (hab : 1 ≤ euclid b a)
    (hx : x ∈ ringAt a h) (hx' : x ∈ ringAt b h)
    (hy : y ∈ ringAt a h) (hy' : y ∈ ringAt b h) (hs : side a b x = side a b y) :
    euclid x y ≤ 50 * √h := by
  have hu := transverse hh hab hx hx' hy hy' hs
  have hf := (sq_le_sq).mpr ((along_chord hh hx hx' hy hy').trans (le_abs_self _))
  have he := projected_span (b-a) a x y
  rw [len_sub] at he
  have hle : h*h ≤ h*euclid b a^2 :=
    mul_le_mul_of_nonneg_left (by nlinarith [hh.2]) hh.1
  rw [← sq_le_sq₀ (euclid_nn _ _) (by positivity),mul_pow,sq_sqrt hh.1]
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos (zero_lt_one.trans_le hab))).mp
  linarith only [he,hu,hf,hle,mul_nonneg hh.1 (sq_nonneg (euclid b a))]

end RsaFormal.ForceFront.DiskDecision
