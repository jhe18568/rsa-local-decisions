import SoftShelteringPoissonRain.Fluctuation.Area.Field

/-! # The second moment of the exact clipped coverage area -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open ProbabilityTheory

variable {W : Set Point}

theorem joint_mean (S : Scene) (T x y) :
    (∫ ω, flag (cover S T x) ω * flag (cover S T y) ω ∂storm) =
      kernel S T (y-x) + theta S T ^ 2 := by
  have h := stationarity S T x y
  rw [cov,cover_probability,cover_probability] at h
  change (∫ ω, (flag (cover S T x) * flag (cover S T y)) ω ∂storm) = _
  rw [flag_mul,flag_mean ((cover_meas _ _ _).inter (cover_meas _ _ _))]
  linarith only [h]

theorem paired_int (S : Scene) (T) (μ : Measure Point) [IsFiniteMeasure μ] :
    Integrable (Function.uncurry fun (ω : Sample) (z : Point × Point) =>
      flag (cover S T z.1) ω * flag (cover S T z.2) ω) (storm.prod (μ.prod μ)) := by
  let A := fun z : Sample × (Point × Point) => (z.2.1,z.1)
  let B := fun z : Sample × (Point × Point) => (z.2.2,z.1)
  have ha : MeasurableSet (A ⁻¹' {z : Point × Sample | z.2 ∈ cover S T z.1}) := (cover_joint S T).preimage (f := A) (measurable_snd.fst.prodMk measurable_fst)
  have hb : MeasurableSet (B ⁻¹' {z : Point × Sample | z.2 ∈ cover S T z.1}) := (cover_joint S T).preimage (f := B) (measurable_snd.snd.prodMk measurable_fst)
  refine ((integrable_const (1:ℝ)).indicator (ha.inter hb)).congr ?_
  refine Eventually.of_forall fun z => ?_
  exact (congrFun (flag_mul (cover S T z.2.1) (cover S T z.2.2)) z.1).symm

theorem second (S : Scene) (T) (hf : volume W ≠ ∞) :
    (∫ ω, (mass S T W ^ 2) ω ∂storm) =
      ∫ z, (kernel S T (z.2-z.1) + theta S T ^ 2)
        ∂(volume.restrict W).prod (volume.restrict W) := by
  let μ := volume.restrict W
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hf
  have he (ω) : (mass S T W ^ 2) ω =
      ∫ z, flag (cover S T z.1) ω * flag (cover S T z.2) ω ∂μ.prod μ := by
    rw [Pi.pow_apply,sq,mass_integral]
    exact (integral_prod_mul (μ := μ) (ν := μ)
      (fun x => flag (cover S T x) ω) (fun y => flag (cover S T y) ω)).symm
  simp_rw [he]
  rw [integral_integral_swap (paired_int S T μ)]
  simp only [joint_mean,μ]

theorem kernel_prod (S : Scene) (T) (μ : Measure Point) [IsFiniteMeasure μ] :
    Integrable (fun z : Point × Point => kernel S T (z.2-z.1)) (μ.prod μ) :=
  (integrable_const (1/4:ℝ)).mono'
    ((kernel_meas S T).comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable
    (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact kernel_abs _ _ _)

theorem variance_pair (S : Scene) (T) (hw : MeasurableSet W) (hf : volume W ≠ ∞) :
    variance (mass S T W) storm = ∫ x in W, ∫ y in W, kernel S T (y-x) := by
  have : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.mpr hf
  rw [variance_eq_sub (mass_L2 S T hw hf),mass_mean S T hf,second S T hf,
    integral_add (kernel_prod _ _ _) (integrable_const _), integral_const,
    integral_prod _ (kernel_prod _ _ _),smul_eq_mul,
    ← univ_prod_univ,measureReal_prod_prod,measureReal_restrict_apply_univ]
  ring

end RsaFormal.ForceFront.Fluctuation
