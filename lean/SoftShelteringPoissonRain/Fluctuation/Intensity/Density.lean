import SoftShelteringPoissonRain.Fluctuation.Intensity.Clique

/-! # Uniform first moment per unit pose volume, with no Palm assumption -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

variable {S : Scene} {C : Set Pose} {z : Point} {r d t : ℝ} {T : ℝ≥0∞}

theorem acceptance_meas (S : Scene) : Measurable (acceptance S) := by
  have h : Antitone (acceptance S) :=
    fun _ _ he => measure_mono (compl_subset_compl.mpr
      (hit_increasing S plane (exclusion S 0) he))
  exact h.measurable

theorem Clique.product (hc : Clique S C) (h : Setup S plane C z r d) (T) :
    storm (hitEvent S plane C T) = poseMeasure C * densityMass S T := by
  rw [plus_eq h]
  have e (x) (hx : x ∈ C) :
      (∫⁻ s in limitTimes T, (afterFirst S plane C T z r d (x,s)).H S) = densityMass S T :=
    setLIntegral_congr_fun (times_meas T) fun s hs => hc.first_hit h.subset hx hs.1 _ _ _ _
  rw [setLIntegral_congr_fun (g := fun _ => densityMass S T) h.target e,setLIntegral_const,mul_comm]

theorem Clique.probability (hc : Clique S C) (hm : MeasurableSet C) (hb : Bornology.IsBounded C)
    (hs : C ⊆ plane) (T) : hitProb S plane C T = poseMeasure.real C * density S T := by
  obtain ⟨_,_,h⟩ := setup_of_bounded S hm hb hs
  rw [hitProb,measureReal_def,hc.product h T,ENNReal.toReal_mul]
  rfl

theorem ground_bounded (S : Scene) (z) : Bornology.IsBounded (ground S plane z) := by
  obtain ⟨_,_,h⟩ := exists_radius S
  exact (ground_setup h plane_meas plane_turns z).bounded

theorem density_finite (S : Scene) (T) : densityMass S T ≠ ∞ := by
  obtain ⟨r,_,h⟩ := exists_radius S
  have he := (ground_clique S 0).product (ground_setup h plane_meas plane_turns 0) T
  rw [ground_mass] at he
  intro ht
  rw [ht,ENNReal.mul_top (isOpen_interior.measure_pos volume S.solid).ne'] at he
  exact measure_ne_top storm _ he

theorem theta_density (S : Scene) (T) : theta S T = area S * density S T := by
  have h := (ground_clique S 0).probability (ground_meas S plane_meas 0)
    (ground_bounded _ _) inter_subset_left T
  rw [measureReal_def,ground_mass] at h
  exact h

theorem density_nonneg (S : Scene) (T) : 0 ≤ density S T := ENNReal.toReal_nonneg

theorem density_le (S : Scene) (T) : density S T ≤ 1 / area S := by
  rw [le_div_iff₀ (area_pos S),mul_comm,← theta_density]
  exact measureReal_le_one

theorem density_ratio (S : Scene) (T) : density S T = theta S T / area S := by
  rw [theta_density,mul_div_cancel_left₀ _ (area_pos S).ne']

theorem density_limit (S : Scene) :
    Tendsto (fun t => density S (ENNReal.ofReal t)) atTop (nhds (density S ⊤)) := by
  simp_rw [density_ratio]
  exact (theta_limit S).div_const _

theorem acceptance_eq (S : Scene) (t : ℝ) :
    (acceptance S t).toReal = emptyProb S plane (exclusion S 0) (ENNReal.ofReal t) := rfl

theorem density_eq (S : Scene) (T) : density S T =
    ∫ s in limitTimes T, emptyProb S plane (exclusion S 0) (ENNReal.ofReal s) := by
  simp_rw [← acceptance_eq]
  exact (integral_toReal (acceptance_meas S).aemeasurable
    (Eventually.of_forall fun _ => measure_lt_top storm _)).symm

end RsaFormal.ForceFront.Fluctuation
