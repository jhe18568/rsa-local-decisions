import SoftShelteringPoissonRain.Fluctuation.Area.Weight

/-! # The 3η/2 near error with clipped or intersected window intervals -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Grid

/-- Numeric input only. The three void brackets can in particular be
the two prefix sums proved in Positive, evaluated at separate budgets. -/
structure Quotes where
  a : Estimate
  b : Estimate
  u : Estimate

def Quotes.valid (q : Quotes) (S : Scene) (T : ℝ≥0∞) (C D : Set Pose) (η : ℝ) :=
  q.a.valid (emptyProb S plane C T) ∧ q.b.valid (emptyProb S plane D T) ∧
  q.u.valid (emptyProb S plane (C ∪ D) T) ∧
  q.a.width ≤ η ∧ q.b.width ≤ η ∧ q.u.width ≤ η

def Quotes.narrows (q : Quotes) (e : Estimate) :=
  (subtract q.a q.b q.u).lo ≤ e.lo ∧ e.hi ≤ (subtract q.a q.b q.u).hi

variable {S : Scene} {T : ℝ≥0∞} {C D : Set Pose} {W : Set Point}
  {w f : Point → ℝ} {d b η E g : ℝ} {m : ℕ}

theorem narrowed {q : Quotes} {e : Estimate}
    (ha : MeasurableSet C) (hb : MeasurableSet D)
    (hq : q.valid S T C D η) (hi : q.narrows e) (he : K S plane C D T ∈ Icc e.lo e.hi) :
    |e.mid-K S plane C D T| ≤ 3/2*η := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hq
  have hw := (subtract_bound plane_meas ha hb h₁ h₂ h₃).2
  have he' : e.width ≤ (subtract q.a q.b q.u).width := sub_le_sub hi.2 hi.1
  exact (midpoint_error he).trans (by linarith only [he',hw,h₄,h₅,h₆])

theorem near_error (hw : Weight w) (hf : Measurable f)
    (he : ∀ h ∈ near b, |f h - kernel S T h| ≤ E) :
    |(∫ h in near b, f h * w h) - localIntegral S T b w| ≤ E*(∫ h in near b, w h) := by
  have hi : IntegrableOn f (near b) := by
    refine (integrableOn_const (C := E+1/4) (near_finite b)).mono' hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (near_meas b)] with h hh
    rw [Real.norm_eq_abs]
    linarith only [abs_sub_abs_le_abs_sub (f h) (kernel S T h),he h hh,kernel_abs S T h]
  have h₁ := hi.mul_bdd hw.meas.aestronglyMeasurable (Eventually.of_forall hw.norm_le)
  have h₂ := (hw.int S T).integrableOn (s := near b)
  rw [localIntegral,← integral_sub h₁ h₂,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (setIntegral_mono_on (h₁.sub h₂).abs
    ((hw.local_int (near_finite b)).const_mul _) (near_meas b) ?_)
  intro h hh
  simp only [← sub_mul,abs_mul,abs_of_nonneg (hw.unit h).1]
  exact mul_le_mul_of_nonneg_right (he h hh) (hw.unit h).1

theorem combined_error (hw : Weight w) (hf : Measurable f) (he : 0 ≤ E)
    (hc : ∀ h ∈ near (radius d m), |f h - kernel S T h| ≤ E)
    {L r} (hL : (∫ h in near (radius d m), w h) ≤ L)
    (hg : |r - ∫ h in near (radius d m), f h * w h| ≤ g) :
    |r - weighted S T w| ≤ E*L + g + tail S T d m := by
  have h := (near_error hw hf hc).trans (mul_le_mul_of_nonneg_left hL he)
  have h' := (abs_sub_le r _ _).trans (add_le_add hg h)
  rw [add_comm g] at h'
  exact (abs_sub_le r _ _).trans (add_le_add h' (hw.truncate S T d m))

theorem eq73 (hw : MeasurableSet W) (hp : 0 < volume.real W)
    (hd : 0 < d) (hη : 0 ≤ η) (hf : Measurable f)
    (hc : ∀ h ∈ near (radius d m), |f h - kernel S T h| ≤ 3/2*η)
    {r} (hg : |r - ∫ h in near (radius d m), f h * alpha W h| ≤ g) :
    |r - unitVariance S T W| ≤ 3/2*η*min (volume.real W) (4*(radius d m)^2) + g + tail S T d m := by
  rw [unit_eq _ _ hw hp]
  exact combined_error (alpha_weight hw hp) hf (by positivity) hc
    (window_near hw hp (by unfold radius; positivity)) hg

end RsaFormal.ForceFront.Fluctuation
