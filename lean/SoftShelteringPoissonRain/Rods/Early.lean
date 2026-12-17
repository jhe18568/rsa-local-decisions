import SoftShelteringPoissonRain.Rods.Weighted

/-! # Exact survival of the one-dimensional already guaranteed but not yet hit part -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real


variable {t T : ℝ}

theorem early_integral (h : 0 < T) :
    (∫ u in (0:ℝ)..1, (1-u) * exp (-(T*u))) = (T-1+exp (-T))/T^2 := by
  let f := fun u => ((u-1)*T+1) * exp (-(T*u))/T^2
  have hf (x : ℝ) : HasDerivAt f ((1-x)*exp (-(T*x))) x := by
    have hx := hasDerivAt_id' x
    have hd := (((((hx.sub_const 1).mul_const T).add_const 1).mul
      (hx.const_mul T).neg.exp).div_const (T^2))
    convert hd using 1
    simp only [Pi.neg_apply]
    field_simp
    ring
  have hi : Continuous (fun x : ℝ => (1-x)*exp (-(T*x))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x)
    (hi.intervalIntegrable _ _)]
  simp only [f,mul_one,mul_zero,neg_zero,exp_zero]
  ring

theorem early_weighted (z : ℝ) (ht : 0 < t) (hT : t ≤ T) :
    storm.real (waitUntil z t T) = t^2 * F t * ∫ u in (0:ℝ)..1, (1-u) * exp (-(T*u)) := by
  let f := fun u => t^2 * F t * ((1-u) * exp (-(T*u)))
  have hf : Continuous f := by unfold f; fun_prop
  have hn : 0 ≤ᵐ[volume.restrict (Ioo 0 1)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hp := F_pos t
    have hs := sub_pos.mpr hu.2
    unfold f; positivity
  rw [measureReal_def,waiting_weight z ht hT,← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le zero_le_one,← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    integral_eq_lintegral_of_nonneg_ae hn hf.aestronglyMeasurable]

/-- The event is G_t intersected with the absence of an actual hit through T.
Both clocks use the same array of proposals on the entire line. -/
theorem early_wait (z : ℝ) (ht : 0 < t) (hT : t ≤ T) :
    storm.real (waitUntil z t T) = t^2 * F t * (T-1+exp (-T))/T^2 := by
  rw [early_weighted z ht hT,early_integral (ht.trans_le hT),mul_div_assoc]

theorem waiting_mass (z : ℝ) (ht : 0 < t) :
    storm.real (waiting z t) = (t-1+exp (-t))*F t := by
  have he : waiting z t =ᵐ[storm] waitUntil z t t := by
    filter_upwards [good] with ω h
    apply propext
    refine ⟨fun hw => ⟨hw,?_⟩,fun hw => hw.1⟩
    apply (tick_gt h ht.le).mpr
    exact not_not.mp (fun hh => hit_closed hh ((old_path h z ht.le).mp hw.2))
  rw [measureReal_congr he,early_wait z ht le_rfl]
  field_simp

end RsaFormal.ForceFront.Rods
