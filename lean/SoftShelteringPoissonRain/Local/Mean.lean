import SoftShelteringPoissonRain.Local.Coverage

/-! # Local error in expected covered area per unit ground area -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Local
open Window

variable {S : Scene}

open Midpoint SoftSheltering
variable {H D : Set Point} {h E : ℝ} {l : Cells}

def fraction (H D : Set Point) (Y : State) :=
  volume.real (D ∩ covered H Y) / volume.real D

def share (H D : Set Point) (p : Pose) :=
  volume.real (D ∩ (poseMotion p).apply '' H) / volume.real D

theorem finite_ground (hd : 0 < volume.real D) : volume D ≠ ∞ := by
  intro h
  simp [Measure.real,h] at hd

theorem covered_meas (hh : MeasurableSet H) (Y : State) : MeasurableSet (covered H Y) :=
  (Finset.finite_toSet Y).measurableSet_biUnion fun p _ =>
    (poseMotion p).toHomeomorph.measurableEmbedding.measurableSet_image' hh

theorem share_integral (hh : MeasurableSet H) (D : Set Point) (p : Pose) :
    share H D p = (∫ z in D, single H z p) / volume.real D := by
  have he : (fun z => single H z p) = ((poseMotion p).apply '' H).indicator (1 : Point → ℝ) := by
    funext z
    simp [single,fiber,indicator]
  have hm : MeasurableSet ((poseMotion p).apply '' H) :=
    (poseMotion p).toHomeomorph.measurableEmbedding.measurableSet_image' hh
  rw [share,he,integral_indicator_one hm,measureReal_restrict_apply hm,inter_comm]

theorem fraction_integral (hh : MeasurableSet H) (D : Set Point) (Y : State) :
    fraction H D Y = (∫ z in D, atPoint H z Y) / volume.real D := by
  unfold fraction atPoint
  rw [integral_indicator_one (covered_meas hh Y),measureReal_restrict_apply (covered_meas hh Y),
    inter_comm]

theorem one_joint (hh : MeasurableSet H) :
    Measurable (fun z : Point × Pose => single H z.1 z.2) :=
  Measurable.ite (fiber_joint hh) measurable_const measurable_const

theorem single_bounds (H : Set Point) (z : Point) (p : Pose) : single H z p ∈ Icc 0 1 := by
  by_cases h : p ∈ fiber H z <;> simp [single,indicator,h]

theorem share_env (hh : MeasurableSet H) (hd : 0 < volume.real D) :
    Envelope (share H D) := by
  let _ := isFiniteMeasure_restrict.mpr (finite_ground hd)
  refine ⟨?_,1,fun p => ⟨div_nonneg measureReal_nonneg hd.le,
    (div_le_one hd).mpr (measureReal_mono inter_subset_left (finite_ground hd))⟩⟩
  rw [show share H D = _ from funext (share_integral hh D)]
  exact (one_joint hh).stronglyMeasurable.integral_prod_left'.measurable.div_const _

theorem fraction_reg (hh : MeasurableSet H) (hd : 0 < volume.real D) :
    Regular (fraction H D) := by
  let _ := isFiniteMeasure_restrict.mpr (finite_ground hd)
  refine ⟨?_,1,fun Y => ?_⟩
  · unfold Reads
    simp_rw [fraction_integral hh]
    exact (point_meas hh).stronglyMeasurable.integral_prod_left'.measurable.div_const _
  · rw [fraction,abs_of_nonneg (div_nonneg measureReal_nonneg hd.le)]
    exact (div_le_one hd).mpr (measureReal_mono inter_subset_left (finite_ground hd))

theorem point_integrable (hh : MeasurableSet H) (hd : 0 < volume.real D) (Y : State) :
    IntegrableOn (fun z => atPoint H z Y) D := by
  let _ := isFiniteMeasure_restrict.mpr (finite_ground hd)
  obtain ⟨a,rfl⟩ := cfg_exists Y
  have hm := (point_meas hh).comp (measurable_prodMk_right (y := a))
  exact bounded_integrable hm fun z => point_bounds H z _

theorem one_integrable (hh : MeasurableSet H) (hd : 0 < volume.real D) (p : Pose) :
    IntegrableOn (fun z => single H z p) D := by
  let _ := isFiniteMeasure_restrict.mpr (finite_ground hd)
  have hm := (one_joint hh).comp (measurable_prodMk_right (y := p))
  exact bounded_integrable hm fun z => single_bounds H z _

/-- On legal RSA tables, the window fraction for open interiors is
exactly additive, including for bodies clipped by the observation window. -/
theorem fraction_sum (S : Scene) (hd : 0 < volume.real D) {Y : State} (hy : Legal S Y) :
    fraction (interior S.K) D Y = ∑ p ∈ Y, share (interior S.K) D p := by
  have hm : MeasurableSet (interior S.K) := isOpen_interior.measurableSet
  rw [fraction_integral hm]
  simp_rw [point_sum S _ hy, share_integral hm]
  rw [integral_finsetSum (f := fun p z => single (interior S.K) z p) Y
    (fun p _ => one_integrable hm hd p), Finset.sum_div]

/-- Union coverage has the required insertion bound even for closed
material whose boundary may overlap an old copy. -/
theorem fraction_control (S : Scene) (hh : MeasurableSet H) (hd : 0 < volume.real D) :
    Controls S (share H D) (fraction H D) := by
  intro Y _ p _
  rw [inc,fraction_integral hh,fraction_integral hh,← sub_div,abs_div,abs_of_pos hd,
    share_integral hh,← integral_sub (point_integrable hh hd _) (point_integrable hh hd _)]
  apply div_le_div_of_nonneg_right _ hd.le
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (one_integrable hh hd p) (Filter.Eventually.of_forall fun z =>
    (Real.norm_eq_abs _).trans_le (point_change H z Y p))

/-- Average the fixed-point bound before dividing by the window area.
No independence between ground points is needed. -/
theorem share_mass (S : Scene) (hh : MeasurableSet H) (hf : volume H ≠ ⊤)
    (hd : 0 < volume.real D) : mass S (share H D) ≤ volume.real H := by
  let _ := isFiniteMeasure_restrict.mpr (finite_ground hd)
  have hi : Integrable (Function.uncurry (single H))
      ((volume.restrict D).prod S.window.μ) :=
    bounded_integrable (one_joint hh) fun z => single_bounds H _ _
  rw [mass,show share H D = _ from funext (share_integral hh D),integral_div,
    ← integral_integral_swap hi,div_le_iff₀ hd]
  have h := integral_mono hi.integral_prod_left (integrable_const (volume.real H))
    (fun z => single_mass S hh hf z)
  rw [setIntegral_const,smul_eq_mul,mul_comm] at h
  exact h

theorem mean_cover (hl : Mesh h 0 S.T l) (hE : Ceiling S E)
    (hk : E*h ≤ 1/4) (hs : 5*(E*h)*(Real.exp (E*S.T)-1) < 1)
    (hh : MeasurableSet H) (hf : volume H ≠ ⊤) (hd : 0 < volume.real D) :
    |approx S l (fraction H D) - P S (fraction H D)| ≤ allowance E h S.T (volume.real H) :=
  (local_midpoint hl hE hk hs (fraction_reg hh hd) (share_env hh hd)
    (fraction_control S hh hd)).trans
      (allowance_mono hE.1 S.pos.le (share_mass S hh hf hd))

/-- If every copy is entirely inside D, its share equals the common
body area divided by the observation area. -/
theorem share_contained (S : Scene) (H D : Set Point)
    (hin : ∀ p ∈ S.F, (poseMotion p).apply '' H ⊆ D) :
    mass S (share H D) = volume.real H * S.window.μ.real univ / volume.real D := by
  have he : share H D =ᵐ[S.window.μ] fun _ => volume.real H / volume.real D := by
    filter_upwards [ae_domain S] with p hp
    rw [share,inter_eq_right.mpr (hin p hp),Measure.real,(poseMotion p).volume_image H]
    rfl
  rw [mass,integral_congr_ae he,integral_const,smul_eq_mul]
  ring

end RsaFormal.ForceFront.Local
