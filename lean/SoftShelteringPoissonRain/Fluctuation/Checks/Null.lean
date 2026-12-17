import SoftShelteringPoissonRain.Fluctuation.Checks.Strict

/-! # Deterministic ages and arbitrary targets in the completed pose measure -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open scoped symmDiff

variable {C D : Set Pose} {S : Scene}

theorem no_tie (t : ℝ) : ∀ᵐ ω ∂storm, ∀ p ∈ raw ω, p.2 ≠ t := by
  have h : base (Prod.snd ⁻¹' {t}) = 0 :=
    le_bot_iff.mp ((Measure.restrict_le_self _).trans_eq (atomless_time t))
  exact supported (measurable_snd (α := Pose) (measurableSet_singleton t)).compl
    (measure_eq_zero_iff_ae_notMem.mp h)

theorem fixed_cut (t : ℝ) : ∀ᵐ ω ∂storm, ∀ p ∈ raw ω,
    p ∈ active (ENNReal.ofReal t) ↔ p.2 ≤ t := by
  filter_upwards [no_tie t,raw_inside MeasurableSet.univ] with ω ht hw p hp
  by_cases h : 0 < t
  · rw [active_finite h]; exact (lt_iff_le_and_ne.trans (and_iff_left (ht p hp)))
  · rw [ENNReal.ofReal_of_nonpos (not_lt.mp h),active_zero]
    exact iff_of_false (notMem_empty _) (fun he => h (lt_of_lt_of_le (hw hp).2 he))

theorem fixed_occupants (S : Scene) (t : ℝ) : ∀ᵐ ω ∂storm, ∀ C : Set Pose,
    occupants S C (ENNReal.ofReal t) (raw ω) =
      {p ∈ winnersAt S (raw ω) | p.1 ∈ C ∧ p.2 ≤ t} := by
  filter_upwards [fixed_cut t,plane_support] with ω ht hw C
  rw [occupants,inter_eq_self_of_subset_left hw]
  ext p
  exact and_congr_right fun h => and_congr Iff.rfl (ht p h.1)

theorem null_targets (h : C =ᵐ[poseMeasure] D) :
    ∀ᵐ ω ∂storm, ∀ p ∈ raw ω, p.1 ∈ C ↔ p.1 ∈ D := by
  let A := toMeasurable poseMeasure (C ∆ D)
  have he : poseMeasure A = 0 := (measure_toMeasurable _).trans
    (measure_symmDiff_eq_zero_iff.mpr h)
  filter_upwards [no_hits_null base Measure.restrict_le_self
    (measurableSet_toMeasurable _ _) he] with ω hw p hp
  have hn : p.1 ∉ C ∆ D := fun hh => hw p hp (subset_toMeasurable _ _ hh)
  simp only [Set.mem_symmDiff] at hn
  tauto

theorem unchanged (h : C =ᵐ[poseMeasure] D) :
    ∀ᵐ ω ∂storm, ∀ (S : Scene) (T : ℝ≥0∞),
      (ω ∈ hitEvent S plane C T ↔ ω ∈ hitEvent S plane D T) ∧
      occupants S C T (raw ω) = occupants S D T (raw ω) := by
  filter_upwards [null_targets h] with ω hw S T
  have he : occupants S C T (raw ω) = occupants S D T (raw ω) := by
    ext p
    exact and_congr_right fun hp => and_congr (hw p hp.1.1) Iff.rfl
  exact ⟨show (occupants S C T (raw ω)).Nonempty ↔ (occupants S D T (raw ω)).Nonempty by rw [he],he⟩

theorem unchanged_Q (S : Scene) (h : C =ᵐ[poseMeasure] D) (T) :
    emptyProb S plane C T = emptyProb S plane D T :=
  measureReal_congr ((unchanged h).mono fun _ he => propext (not_congr (he S T).1))

theorem representative (S : Scene) (hm : NullMeasurableSet C poseMeasure) (hb : Bornology.IsBounded C) :
    ∃ D : Set Pose, (∃ r d, Setup S plane D 0 r d) ∧ C =ᵐ[poseMeasure] D ∧
      ∀ T, emptyProb S plane C T = emptyProb S plane D T ∧ number S C T =ᵐ[storm] number S D T := by
  let D := (plane ∩ closure C) ∩ toMeasurable poseMeasure C
  have h : C =ᵐ[poseMeasure] D := by
    filter_upwards [turn_ae,hm.toMeasurable_ae_eq] with p hp he
    exact propext ⟨fun hh => ⟨⟨hp,subset_closure hh⟩,he.symm ▸ hh⟩,fun h' => he ▸ h'.2⟩
  have hd : MeasurableSet D :=
    (plane_meas.inter isClosed_closure.measurableSet).inter (measurableSet_toMeasurable _ _)
  exact ⟨D,setup_of_bounded S hd (hb.closure.subset (fun _ h => h.1.2)) (fun _ h => h.1.1),
    h,fun T => ⟨unchanged_Q S h T,(unchanged h).mono fun _ he =>
      congrArg Measure.count.real (he S T).2⟩⟩

end RsaFormal.ForceFront.Fluctuation
