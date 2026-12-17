import SoftShelteringPoissonRain.Saturation.Schedule

/-! # Point probability and expected fraction covered by the actual interior union -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

open SoftSheltering Filter
open RsaFormal.ForceFront.Late.Frame
variable {S U : Scene} {F : Late.Frame} {Ω : Set Pose} {t : ℝ}

/-- Coverage is defined for the entire accepted configuration. -/
def materialUnion (S : Scene) (X : Sky) :=
  {z : Point | struck S (fiber (interior S.K) z) X}

def pointProbability (S : Scene) (μ : Measure Sample) (z : Point) :=
  μ.real {ω | z ∈ materialUnion S (raw ω)}

def groundFraction (S : Scene) (D : Set Point) (X : Sky) :=
  volume.real (D ∩ materialUnion S X) / volume.real D

def areaMean (S : Scene) (μ : Measure Sample) (D : Set Point) :=
  ∫ ω, groundFraction S D (raw ω) ∂μ

theorem material_joint (S : Scene) :
    MeasurableSet {z : Point × Sample | z.1 ∈ materialUnion S (raw z.2)} := by
  have he (z : Point × Sample) : z.1 ∈ materialUnion S (raw z.2) ↔
      ∃ q ∈ raw z.2, chosen S (raw z.2) q ∧ q.1 ∈ fiber (interior S.K) z.1 := by
    simp [materialUnion,struck,winnersAt,and_assoc]
  simp only [he]
  exact (search measurable_snd
    (P := fun z q => chosen S (raw z.2) q ∧ q.1 ∈ fiber (interior S.K) z.1)
    (((chosen_meas S).comp (measurable_fst.snd.prodMk measurable_snd)).and
      ((fiber_joint (H := interior S.K) isOpen_interior.measurableSet).mem.comp
        (f := fun z : (Point × Sample) × Atom => (z.1.1,z.2.1))
        (measurable_fst.fst.prodMk measurable_snd.fst)))).setOf

theorem point_measurable (S : Scene) (μ : Measure Sample) [SFinite μ] :
    Measurable (pointProbability S μ) :=
  (measurable_measure_prodMk_left (ν := μ) (material_joint S)).ennreal_toReal

/-- The average is the expectation of the actual union area, not a
spatial homogeneity assumption. -/
theorem area_identity (S : Scene) (μ : Measure Sample) [IsProbabilityMeasure μ]
    {D : Set Point} (hd : 0 < volume.real D) :
    areaMean S μ D = (∫ z in D, pointProbability S μ z) / volume.real D := by
  have : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr (finite_ground hd)
  let A := {z : Point × Sample | z.1 ∈ materialUnion S (raw z.2)}
  let f (z : Point) (ω : Sample) := A.indicator (fun _ => (1:ℝ)) (z,ω)
  have hi : Integrable (Function.uncurry f) ((volume.restrict D).prod μ) :=
    (integrable_const (1:ℝ)).indicator (material_joint S)
  have h₁ (z) : pointProbability S μ z = ∫ ω, f z ω ∂μ :=
    (integral_indicator_one ((material_joint S).preimage (measurable_prodMk_left (x := z)))).symm
  have h₂ (ω) : volume.real (D ∩ materialUnion S (raw ω)) = ∫ z in D, f z ω := by
    have hm : MeasurableSet (materialUnion S (raw ω)) :=
      (material_joint S).preimage (measurable_prodMk_right (y := ω))
    have he : (fun z => f z ω) = (materialUnion S (raw ω)).indicator (1 : Point → ℝ) := by
      ext; simp [f,A,indicator]
    rw [he,integral_indicator_one hm,measureReal_restrict_apply hm,inter_comm]
  simp_rw [areaMean,groundFraction,h₂,h₁]
  rw [integral_div,integral_integral_swap hi]

theorem point_on (hk : S.K = U.K) {C : Set Pose} {z}
    (hc : C = Ω ∩ fiber (interior S.K) z) {X} (hs : X ⊆ Ω ×ˢ Ioi (0:ℝ)) :
    struck U C X ↔ z ∈ materialUnion S X := by
  rw [struck,materialUnion,mem_ofPred_eq,struck,winners_eq hk,hc]
  exact exists_congr fun p => and_congr_right fun hp => and_iff_right (hs hp.1).1

theorem target_final (hf : F.Fits S.K) (hΩ : MeasurableSet Ω) (hb : Turns Ω) (z : Point) :
    (target S F hΩ hb z).terminal Ω = pointProbability S (law Ω) z := by
  rw [Zone.terminal_probability _ hΩ]
  exact measureReal_congr ((raw_inside hΩ).mono fun _ hs => propext
    (point_on (S := S) (U := observer S F hΩ hb z) rfl (target_C hf hΩ hb z) hs))

theorem target_prefix (hf : F.Fits S.K) (hΩ : MeasurableSet Ω) (hb : Turns Ω)
    (t : ℝ) (z : Point) :
    (target S F hΩ hb z).θ Ω t = pointProbability S (old Ω t) z := by
  let U := observer S F hΩ hb z
  let Z := target S F hΩ hb z
  rw [Zone.θ,now,expect_event _ _ Z.I_meas]
  refine measureReal_congr ((old_regular U hΩ t).mono fun x h => ?_)
  exact propext ((Z.hit_seen h).trans
    (point_on (S := S) (U := U) rfl (target_C hf hΩ hb z) h.2.2))

theorem point_limit (S : Scene) (hΩ : MeasurableSet Ω) (hb : Turns Ω) (z : Point) :
    Tendsto (fun t => pointProbability S (old Ω t) z) atTop (nhds (pointProbability S (law Ω) z)) := by
  obtain ⟨F,hf⟩ := Late.Frame.exists_fit S.compact S.solid
  have h := (target S F hΩ hb z).convergence hΩ
  simp_rw [← target_prefix hf hΩ hb,← target_final hf hΩ hb]
  exact h

theorem area_converges (S : Scene) (hΩ : MeasurableSet Ω) (hb : Turns Ω)
    {D : Set Point} (hd : 0 < volume.real D) :
    Tendsto (fun t => areaMean S (old Ω t) D) atTop (nhds (areaMean S (law Ω) D)) := by
  have : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr (finite_ground hd)
  simp_rw [area_identity _ _ hd]
  refine Tendsto.div_const (tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun _ => (point_measurable _ _).aestronglyMeasurable)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_)
    (integrable_const _) (Eventually.of_forall (point_limit S hΩ hb))) _
  exact (Real.norm_of_nonneg measureReal_nonneg).trans_le measureReal_le_one

end RsaFormal.ForceFront.Saturation
