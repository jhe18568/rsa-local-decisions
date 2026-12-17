import SoftShelteringPoissonRain.Saturation.Integrate

/-! # A terminating interval for expected covered area in arbitrary bounded domains -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

open Filter
namespace Ground
variable (S : Scene)

variable {D : Set Point} {t a ε : ℝ} {l : Cells}

theorem undecided_meas (ht : 0 < t) :
    Measurable (fun z => (covers S z).undecided S.F t) := by
  have he (z) := observed_eq S ht (Zone.event_unit (covers S z).A_meas).1
  simp_rw [Zone.undecided,he]
  exact (undecided S).exact _

theorem undecided_bounds (t : ℝ) (z : Point) :
    (covers S z).undecided S.F t ∈ Icc 0 1 := by
  rw [Zone.undecided,now,expect_event _ _ (covers S z).A_meas]
  exact ⟨measureReal_nonneg,measureReal_le_one⟩

theorem undecided_mean_limit (π : Measure Point) [IsProbabilityMeasure π] :
    Tendsto (fun t => ∫ z, (covers S z).undecided S.F t ∂π) atTop (nhds 0) := by
  have he : (0:ℝ) = ∫ _ : Point, (0:ℝ) ∂π := by simp
  conv_rhs => rw [he]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    ((eventually_gt_atTop (0:ℝ)).mono fun _ ht => (undecided_meas S ht).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun z => ?_) (integrable_const _)
    (Eventually.of_forall fun z => (covers S z).undecided_limit S.borel (covers S z).encloses_self)
  exact (Real.norm_of_nonneg (undecided_bounds S t z).1).trans_le (undecided_bounds S t z).2

theorem mean_width (π : Measure Point) [IsProbabilityMeasure π] (ht : 0 < t)
    {h : ℝ} (hl : Mesh h 0 t l) :
    let U := setTime S ht
    (average π (fun z => (covers S z).report U l)).width 0 =
        1 - Midpoint.Z U.window l + ∫ z, (covers S z).qA U l ∂π ∧
    (∫ z, (covers S z).qA U l ∂π) ≤ ∫ z, (covers S z).undecided S.F t ∂π := by
  intro U
  have hi : Integrable (fun z => (covers S z).qA U l) π :=
    midpoint_int U π (undecided S) (fun _ => Zone.event_unit (covers S _).A_meas) hl
  rw [average_width (integrated S U _ hl)]
  constructor
  · simp_rw [Zone.exact_width, mul_zero,add_zero]
    rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul]
  · refine integral_mono hi (bounded_integrable (undecided_meas S ht) (undecided_bounds S t)) ?_
    intro z
    exact ((full_time S ht hl z).2.2).trans_eq (add_zero _)

def rule (t ε : ℝ) (N : ℕ) :=
  dyadic (divisions N (ε/5)) (shapeE S.K)⁻¹ t

def result (ht : 0 < t) (D : Set Point) (ε : ℝ) (N : ℕ) :=
  average (uniform D) (fun z => (covers S z).report (setTime S ht) (rule S t ε N))

/-- Use a common ordinary prefix and the whole bounded pose window.
This permits integration over z without selecting different meshes for
different points. Exact averaged masses are an admissible lower report. -/
theorem stop {ι : Type} [Fintype ι] (G : Tiling S ι)
    (ha : 0 < a) (hd : 0 < volume.real D) (hε : 0 < ε) :
    ∃ N, ∀ k ≥ N, ∀ p : Report,
      p.accurate (result S (horizon_pos ha k) D ε (Fintype.card ι)) ε →
      p.containsBoth 0 (areaMean S (law S.F) D)
        (areaMean S (law S.F) D - areaMean S (old S.F (horizon a k)) D) ∧
      p.width 0 ≤ ε := by
  have := uniform_prob hd
  have hh := (undecided_mean_limit S (uniform D)).comp (horizon_grows ha)
  refine eventually_atTop.mp ?_
  filter_upwards [hh.eventually_le_const (show 0 < ε/5 by positivity)] with k hk
  let t := horizon a k
  have ht : 0 < t := horizon_pos ha k
  let b := divisions (Fintype.card ι) (ε/5)
  have hb : 0 < b := divisions_pos _ _
  have hE := (shape_ceiling S).1
  have hm : Mesh t 0 t (rule S t ε (Fintype.card ι)) :=
    (dyadic_mesh (inv_pos.mpr hE) ht hb).2.1
  have hz := (tilingAt G ht).dyadic_defect (shape_ceiling S)
    (inv_pos.mpr hE) (mul_inv_cancel₀ hE.ne').le hb
  have h₁ : 1 - Midpoint.Z (setTime S ht).window (rule S t ε (Fintype.card ι)) ≤ ε/5 :=
    (hz.2.1.trans hz.2.2).trans (time_ok _ (by positivity))
  obtain ⟨he,hq⟩ := mean_width S (uniform D) ht hm
  have h₂ := hq.trans hk
  intro p hp
  obtain ⟨h,hp'⟩ := Report.enlarge hp.1 (area_interval S ht hm hd)
  refine ⟨h,?_⟩
  rw [hp',result,he]
  exact (add_le_add (add_le_add h₁ h₂) hp.2).trans (by linarith)

end Ground
end RsaFormal.ForceFront.Saturation
