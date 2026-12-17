import SoftShelteringPoissonRain.Fluctuation.Boundary.Restricted

/-! # Second moment identity without using stationarity of the truncated field -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open ProbabilityTheory
namespace Edge

variable {C : Set Pose} {W : Set Point}

theorem readout_mean (S : Scene) (T) (hc : MeasurableSet C) (hf : volume W ≠ ∞) :
    (∫ ω, readout S T C W ω ∂storm) = ∫ x in W, storm.real (event S T C x) := by
  have : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.mpr hf
  have h : Integrable (Function.uncurry (field S T C)) (storm.prod (volume.restrict W)) :=
    (integrable_const (1:ℝ)).mono' (field_meas _ _ hc).aestronglyMeasurable
      (Eventually.of_forall fun _ => field_norm _ _ _ _ _)
  unfold readout
  rw [integral_integral_swap h]
  simp only [field,flag_mean (event_measurable S T hc _)]

theorem product_int (S : Scene) (T) (hc : MeasurableSet C)
    (μ : Measure Point) [IsFiniteMeasure μ] :
    Integrable (Function.uncurry fun ω (z : Point × Point) =>
      field S T C ω z.1 * field S T C ω z.2) (storm.prod (μ.prod μ)) := by
  let A := fun z : Sample × (Point × Point) => (z.2.1,z.1)
  let B := fun z : Sample × (Point × Point) => (z.2.2,z.1)
  have ha : MeasurableSet (A ⁻¹' {z : Point × Sample | z.2 ∈ event S T C z.1}) := (field_joint S T hc).preimage (f := A) (measurable_snd.fst.prodMk measurable_fst)
  have hb : MeasurableSet (B ⁻¹' {z : Point × Sample | z.2 ∈ event S T C z.1}) := (field_joint S T hc).preimage (f := B) (measurable_snd.snd.prodMk measurable_fst)
  refine ((integrable_const (1:ℝ)).indicator (ha.inter hb)).congr ?_
  refine Eventually.of_forall fun z => ?_
  exact (congrFun (flag_mul (event S T C z.2.1) (event S T C z.2.2)) z.1).symm

theorem readout_second (S : Scene) (T) (hc : MeasurableSet C) (hf : volume W ≠ ∞) :
    (∫ ω, (readout S T C W ^ 2) ω ∂storm) =
      ∫ z, storm.real (event S T C z.1 ∩ event S T C z.2)
        ∂(volume.restrict W).prod (volume.restrict W) := by
  let μ := volume.restrict W
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hf
  have he (ω) : (readout S T C W ^ 2) ω =
      ∫ z, field S T C ω z.1 * field S T C ω z.2 ∂μ.prod μ := by
    rw [Pi.pow_apply,sq,integral_prod_mul (field S T C ω) (field S T C ω)]
    rfl
  simp_rw [he]
  rw [integral_integral_swap (product_int S T hc μ)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change (∫ ω, (flag _ * flag _) ω ∂storm) = _
  rw [flag_mul,flag_mean ((event_measurable S T hc _).inter (event_measurable S T hc _))]

theorem readout_variance (S : Scene) (T) (hc : MeasurableSet C) (hf : volume W ≠ ∞) :
    variance (readout S T C W) storm = ∫ x in W, ∫ y in W, pair S T C x y := by
  let μ := volume.restrict W
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hf
  let f := fun x => storm.real (event S T C x)
  let g := fun z : Point × Point => storm.real (event S T C z.1 ∩ event S T C z.2)
  have hi : Integrable f μ := (integrable_const (1:ℝ)).mono'
    (measurable_measure_prodMk_left (ν := storm) (field_joint S T hc)).ennreal_toReal.aestronglyMeasurable
    (Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hg : Integrable g (μ.prod μ) := by
    have he : g = Function.uncurry (pair S T C) + fun z : Point × Point => f z.1 * f z.2 :=
      funext fun z => (sub_add_cancel _ _).symm
    rw [he]
    exact (pair_int S T hc μ μ).add (hi.mul_prod hi)
  rw [variance_eq_sub (readout_L2 S T hc hf),readout_mean S T hc hf,readout_second S T hc hf,
    sq,← integral_prod_mul (μ := μ) (ν := μ) f f,← integral_sub hg (hi.mul_prod hi),
    integral_integral (pair_int S T hc μ μ)]
  rfl

end Edge

end RsaFormal.ForceFront.Fluctuation
