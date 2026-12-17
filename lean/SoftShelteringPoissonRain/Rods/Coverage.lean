import SoftShelteringPoissonRain.Rods.Tail

/-! # Terminal coverage and a vanishing boundary term without a tail expansion -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

open scoped Topology

theorem event_limit {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {A : ι → Set Sample} {B : Set Sample} (ha : ∀ i, MeasurableSet (A i)) (hb : MeasurableSet B)
    (he : ∀ᵐ ω ∂storm, ∀ᶠ i in l, ω ∈ A i ↔ ω ∈ B) :
    Tendsto (fun i => storm.real (A i)) l (𝓝 (storm.real B)) := by
  simp_rw [← integral_indicator_one hb,← integral_indicator_one (ha _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun i => (measurable_one.indicator (ha i)).aestronglyMeasurable)
    (Eventually.of_forall fun i => Eventually.of_forall fun ω => ?_) (integrable_const _) ?_
  · by_cases h : ω ∈ A i <;> simp [h]
  · filter_upwards [he] with ω h
    apply tendsto_const_nhds.congr'
    filter_upwards [h] with i hi
    by_cases h : ω ∈ B <;> simp [h,hi]

theorem terminal_limit (z : ℝ) : Tendsto (fraction z) atTop (𝓝 (theta z)) := by
  refine event_limit (fun t => (hit_meas z).preimage (cut_meas (Pocket.byTime_meas t)))
    (hit_meas z) ?_
  filter_upwards [good] with ω hw
  change ∀ᶠ t : ℝ in atTop, hit z (raw (cut (Pocket.byTime t) ω)) ↔ hit z (raw ω)
  by_cases h : hit z (raw ω)
  · obtain ⟨p,hp,hz⟩ := hit_iff.mp h
    filter_upwards [eventually_ge_atTop p.2] with t ht
    rw [raw_cut,iff_true_intro h,iff_true,hit_iff,accepted_through hw]
    exact ⟨p,⟨hp,ht⟩,hz⟩
  · refine Eventually.of_forall fun t => ?_
    rw [raw_cut,iff_false_intro h,iff_false,hit_iff,accepted_through hw]
    exact fun ⟨p,hp,hh⟩ => h (hit_iff.mpr ⟨p,hp.1,hh⟩)

def primitive (t : ℝ) := ∫ s in (0:ℝ)..t, F s

@[fun_prop] theorem primitive_cont : Continuous primitive :=
  intervalIntegral.continuous_primitive (fun _ _ => F_cont.intervalIntegrable _ _) _

theorem primitive_deriv (t) : HasDerivAt primitive (F t) t :=
  intervalIntegral.integral_hasDerivAt_right (F_cont.intervalIntegrable 0 t)
    (F_cont.stronglyMeasurableAtFilter _ _) F_cont.continuousAt

theorem primitive_limit (z : ℝ) : Tendsto primitive atTop (𝓝 (theta z)) :=
  (terminal_limit z).congr' ((eventually_ge_atTop (0:ℝ)).mono fun _ ht => coverage z ht)

theorem theta_integral (z : ℝ) : theta z = ∫ t in Ioi (0:ℝ), F t := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg (a := 0) primitive_cont.continuousWithinAt
    (fun x _ => primitive_deriv x) (fun x _ => (F_pos x).le) (primitive_limit z)
  simpa [primitive] using h.symm

theorem F_anti {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : F t ≤ F s := by
  rw [← width_two 0 (hs.trans hst),← width_two 0 hs]
  exact Q_anti _ _ hst

theorem boundary_control {t : ℝ} (ht : 0 ≤ t) :
    t*F t ≤ 2 * (primitive t - primitive (t/2)) := by
  have ht' : t/2 ≤ t := by linarith
  have hd : (∫ _ in t/2..t, F t) ≤ ∫ u in t/2..t, F u :=
    intervalIntegral.integral_mono_on ht' intervalIntegrable_const (F_cont.intervalIntegrable _ _)
      fun u hu => F_anti (by linarith [hu.1]) hu.2
  have he := intervalIntegral.integral_add_adjacent_intervals
    (F_cont.intervalIntegrable 0 (t/2) (μ := volume)) (F_cont.intervalIntegrable (t/2) t)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hd
  unfold primitive
  linarith only [he,hd]

theorem boundary_limit : Tendsto (fun t => t*F t) atTop (𝓝 0) := by
  have h := primitive_limit 0
  have hf := (h.sub (h.comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2)))).const_mul 2
  rw [sub_self,mul_zero] at hf
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf
  · exact (eventually_ge_atTop (0:ℝ)).mono fun t ht => mul_nonneg ht (F_pos _).le
  · exact (eventually_ge_atTop (0:ℝ)).mono fun _ ht => boundary_control ht

theorem F_limit : Tendsto F atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds boundary_limit
    (Eventually.of_forall fun _ => (F_pos _).le)
  exact (eventually_ge_atTop (1:ℝ)).mono fun _ ht => le_mul_of_one_le_left (F_pos _).le ht

end RsaFormal.ForceFront.Rods
