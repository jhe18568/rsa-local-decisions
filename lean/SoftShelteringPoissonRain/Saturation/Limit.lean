import SoftShelteringPoissonRain.Saturation.Clearing

/-! # Terminal and prefix observables, as expectations of the actual histories -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

open Filter
variable {S : Scene} {Ω : Set Pose} {A : Set State} {f g : Test}

def expect (S : Scene) (μ : Measure Sample) (f : Test) :=
  ∫ ω, f (seen S (raw ω)) ∂μ

abbrev now (S : Scene) (Ω : Set Pose) (t : ℝ) (f : Test) := expect S (old Ω t) f

abbrev finalMean (S : Scene) (Ω : Set Pose) (f : Test) := expect S (law Ω) f

theorem read_meas (S : Scene) (hf : Reads f) : Measurable (fun ω => f (seen S (raw ω))) :=
  fun B hB => seen_meas S (B := f ⁻¹' B) (hf hB)

theorem read_int (S : Scene) (μ : Measure Sample) [IsFiniteMeasure μ] (hf : UnitTest f) :
    Integrable (fun ω => f (seen S (raw ω))) μ :=
  bounded_integrable (read_meas S hf.1) fun _ => hf.2 _

theorem expect_mono (S : Scene) (μ : Measure Sample) [IsFiniteMeasure μ]
    (hf : UnitTest f) (hg : UnitTest g) (he : ∀ Y, f Y ≤ g Y) :
    expect S μ f ≤ expect S μ g :=
  integral_mono (read_int _ _ hf) (read_int _ _ hg) fun _ => he _

theorem expect_nn (S : Scene) (μ : Measure Sample) (hf : UnitTest f) :
    0 ≤ expect S μ f := integral_nonneg fun _ => (hf.2 _).1

theorem expect_event (S : Scene) (μ : Measure Sample) (hA : MeasurableSet (cfg ⁻¹' A)) :
    expect S μ (Zone.event A) = μ.real {ω | seen S (raw ω) ∈ A} := by
  have he : (fun ω => Zone.event A (seen S (raw ω))) =
      {ω | seen S (raw ω) ∈ A}.indicator (1 : Sample → ℝ) := by
    funext; simp [Zone.event,indicator]
  rw [expect,he,integral_indicator_one (seen_meas S hA)]

theorem now_eq (S : Scene) (Ω : Set Pose) (t : ℝ) (hf : Reads f) :
    now S Ω t f = ∫ ω, f (seen S (past t (raw ω))) ∂law Ω := by
  have hm := cut_law_raw (intensity Ω) (earlier_meas t)
  rw [now,expect,old,← hm.map_eq,
    integral_map hm.measurable.aemeasurable (read_meas S hf).aestronglyMeasurable]
  simp only [raw_cut,past,law]

theorem expect_limit (S : Scene) (hΩ : MeasurableSet Ω) (hf : UnitTest f) :
    Tendsto (fun t => now S Ω t f) atTop (nhds (finalMean S Ω f)) := by
  simp_rw [now_eq S Ω _ hf.1]
  refine tendsto_integral_filter_of_dominated_convergence (f := fun ω => f (seen S (raw ω)))
    (fun _ => 1) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun t => by
      have he := (read_meas S hf.1).comp (cut_meas (earlier_meas t))
      simp only [Function.comp_def,raw_cut] at he
      exact he.aestronglyMeasurable
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
      (Real.norm_of_nonneg (hf.2 _).1).trans_le (hf.2 _).2
  · filter_upwards [regular S hΩ] with ω h
    apply tendsto_const_nhds.congr'
    filter_upwards [stabilizes h] with t he
    rw [he]

theorem vanishing_event (S : Scene) (hΩ : MeasurableSet Ω)
    (hA : MeasurableSet (cfg ⁻¹' A)) (he : ∀ᵐ ω ∂law Ω, seen S (raw ω) ∉ A) :
    Tendsto (fun t => now S Ω t (Zone.event A)) atTop (nhds 0) := by
  have h := expect_limit S hΩ (Zone.event_unit hA)
  rwa [finalMean,expect_event S _ hA,measureReal_def,
    (show law Ω {ω | seen S (raw ω) ∈ A} = 0 from measure_eq_zero_iff_ae_notMem.mpr he),ENNReal.toReal_zero] at h

def openSet (S : Scene) (B : Set Pose) : Set State := {Y | 0 < S.window.μ (B ∩ free S Y)}

theorem open_meas (S : Scene) {B} (hb : MeasurableSet B) :
    MeasurableSet (cfg ⁻¹' openSet S B) :=
  measurableSet_lt measurable_const (measurable_measure_prodMk_left
    ((hb.preimage measurable_snd).inter (free_joint S)))

theorem vanishing (hΩ : MeasurableSet Ω) (hs : S.F ⊆ Ω) {B} (hb : MeasurableSet B)
    (hg : Shield S Ω B) :
    Tendsto (fun t => now S Ω t (Zone.event (openSet S B))) atTop (nhds 0) :=
  vanishing_event S hΩ (open_meas S hb) (cleared hΩ hs hg hb)

namespace Zone
variable (Z : Zone S)

/-- Geometric hypothesis for a bounded observation inside an arbitrary
pose domain. This only restricts the locations of possible collisions. -/
def Encloses (Ω : Set Pose) := S.F ⊆ Ω ∧ Shield S Ω (Z.C ∪ Z.H)

theorem encloses_self : Z.Encloses S.F :=
  ⟨Subset.rfl,fun _ _ _ h _ => h⟩

theorem Encloses.neighbor {Z : Zone S} (h : Z.Encloses Ω)
    {p q} (hp : p ∈ Z.C ∪ Z.H) (hq : q ∈ Ω) (hc : S.collide p q) : q ∈ Z.W :=
  Z.guard hp (h.2 _ hp _ hq hc) hc

abbrev θ (Ω : Set Pose) (t : ℝ) := now S Ω t (event Z.I)

abbrev terminal (Ω : Set Pose) := finalMean S Ω (event Z.I)

abbrev undecided (Ω : Set Pose) (t : ℝ) := now S Ω t (event Z.A)

abbrev live (Ω : Set Pose) (t : ℝ) := now S Ω t (event (openSet S Z.C))

theorem terminal_probability (hΩ : MeasurableSet Ω) :
    Z.terminal Ω = (law Ω).real {ω | struck S Z.C (raw ω)} := by
  rw [terminal,finalMean,expect_event S _ Z.I_meas]
  exact measureReal_congr ((regular S hΩ).mono fun _ h => propext (Z.hit_seen h))

theorem convergence (hΩ : MeasurableSet Ω) :
    Tendsto (Z.θ Ω) atTop (nhds (Z.terminal Ω)) :=
  expect_limit S hΩ (event_unit Z.I_meas)

theorem live_limit (hΩ : MeasurableSet Ω) (h : Z.Encloses Ω) :
    Tendsto (Z.live Ω) atTop (nhds 0) :=
  vanishing hΩ h.1 Z.meas (h.2.mono subset_union_left)

theorem undecided_le (Ω : Set Pose) (t : ℝ) : Z.undecided Ω t ≤ Z.live Ω t := by
  rw [undecided,live,now,now,expect_event _ _ Z.A_meas,expect_event _ _ (open_meas _ Z.meas)]
  exact measureReal_mono fun _ h => h.1

theorem undecided_limit (hΩ : MeasurableSet Ω) (h : Z.Encloses Ω) :
    Tendsto (Z.undecided Ω) atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (Z.live_limit hΩ h)
    (fun _ => expect_nn S _ (event_unit Z.A_meas)) (Z.undecided_le Ω)

end Zone
end RsaFormal.ForceFront.Saturation
