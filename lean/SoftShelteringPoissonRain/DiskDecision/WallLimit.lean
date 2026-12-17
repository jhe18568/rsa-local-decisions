import SoftShelteringPoissonRain.DiskDecision.Exhaustion

/-! # Convergence of the joint clock law, uniform in all Borel clock events -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


open scoped Topology

def clocks (z : Point) (ω : Sample) := (tau z ω,decisionAt z ω,materialTime z ω)

theorem clocks_meas (z) : Measurable (clocks z) :=
  (tau_meas _).prodMk ((decision_meas _).prodMk (material_meas _))

variable {D : ℕ → Set Pose} {Ω : Set Pose}

def disagreementSet (z : Point) (D : Set Pose) :=
  {ω | clocks z (inWindow D ω) ≠ clocks z ω}

theorem disagreementSet_meas (z) (hm : MeasurableSet Ω) :
    MeasurableSet (disagreementSet z Ω) :=
  (measurableSet_eq_fun ((clocks_meas z).comp
    (cut_meas (show MeasurableSet (space Ω) from hm.preimage measurable_fst))) (clocks_meas z)).compl

theorem wall_error (z) (hd : exhausts D) (hm : ∀ k, MeasurableSet (D k)) :
    Tendsto (fun k => (law plane).real (disagreementSet z (D k))) atTop (𝓝 0) := by
  have he (k) := disagreementSet_meas z (hm k)
  simp_rw [← integral_indicator_one (he _)]
  rw [← integral_zero Sample ℝ (μ := law plane)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun i => (measurable_one.indicator (he i)).aestronglyMeasurable)
    (Eventually.of_forall fun i => Eventually.of_forall fun ω => ?_) (integrable_const _) ?_
  · by_cases h : ω ∈ disagreementSet z (D i) <;> simp [h]
  · filter_upwards [all_time_exhaustion z hd] with ω h
    apply tendsto_const_nhds.congr'
    filter_upwards [h] with k hk
    have hh : clocks z (inWindow (D k) ω) = clocks z ω :=
      Prod.ext hk.2.2.1 (Prod.ext hk.2.2.2.1 hk.2.2.2.2)
    exact (indicator_of_notMem (show ω ∉ disagreementSet z (D k) from not_not_intro hh) _).symm

theorem wall_bound (z) (hm : MeasurableSet Ω) (hs : Ω ⊆ plane)
    {E : Set (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞)} (he : MeasurableSet E) :
    |(law Ω).real (clocks z ⁻¹' E) - (law plane).real (clocks z ⁻¹' E)| ≤
      (law plane).real (disagreementSet z Ω) := by
  have hp := (window_law hm hs).measure_preimage (he.preimage (clocks_meas z)).nullMeasurableSet
  rw [measureReal_def,← hp,← measureReal_def,abs_sub_le_iff]
  let A := clocks z ⁻¹' E
  let B := inWindow Ω ⁻¹' A
  let C := disagreementSet z Ω
  have h₁ : B ⊆ C ∪ A := fun ω h => or_iff_not_imp_left.mpr fun hn =>
    (congrArg (· ∈ E) (show clocks z (inWindow Ω ω) = clocks z ω from not_not.mp hn)).mp h
  have h₂ : A ⊆ C ∪ B := fun ω h => or_iff_not_imp_left.mpr fun hn =>
    (congrArg (· ∈ E) (show clocks z (inWindow Ω ω) = clocks z ω from not_not.mp hn)).mpr h
  exact ⟨sub_le_iff_le_add.mpr ((measureReal_mono h₁).trans (measureReal_union_le C A)),
    sub_le_iff_le_add.mpr ((measureReal_mono h₂).trans (measureReal_union_le C B))⟩

/-- A single error tending to zero controls *all* joint events of the
three clocks. This is an absolute error bound and entails no uniform
relative approximation of a vanishing tail. -/
theorem wall_limit (z) (hd : exhausts D) (hm : ∀ k, MeasurableSet (D k))
    (hs : ∀ k, D k ⊆ plane) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ k, ∀ E, MeasurableSet E →
      |(law (D k)).real (clocks z ⁻¹' E) - (law plane).real (clocks z ⁻¹' E)| ≤ ε k :=
  ⟨_,wall_error z hd hm,fun k _ he => wall_bound z (hm k) (hs k) he⟩

def expanding (z : Point) (k : ℕ) := ball z (3+k)

theorem expanding_exhausts (z) : exhausts (expanding z) := by
  intro p hp
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (euclid p.2 z))] with k hk
  exact ⟨hp,by linarith⟩

theorem expanding_valid (z k) :
    MeasurableSet (expanding z k) ∧ Bornology.IsBounded (expanding z k) ∧
      expanding z k ⊆ plane ∧ (query z).Encloses (expanding z k) := by
  have hs : expanding z k ⊆ plane := fun _ hp => hp.1
  refine ⟨ball_meas _ _,(Disk.win_compact _ _).isBounded.subset (ball_sub _ _),
    hs,⟨fun p h => ⟨h.1,?_⟩,fun p hp q hq => (enclosing_query z).2 p hp q (hs hq)⟩⟩
  exact (show euclid p.2 z < 3 from h.2).trans_le (le_add_of_nonneg_right (Nat.cast_nonneg _))

end RsaFormal.ForceFront.DiskDecision
