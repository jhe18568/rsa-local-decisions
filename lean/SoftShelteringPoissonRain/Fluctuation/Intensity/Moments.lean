import SoftShelteringPoissonRain.Fluctuation.Intensity.Actual

/-! # Both moments of real counts, with the diagonal and all cross terms -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open ProbabilityTheory

variable {S : Scene} {C D : Set Pose} {T : ℝ≥0∞}

theorem cov_ae {X Y U V : Sample → ℝ} (hx : X =ᵐ[storm] U) (hy : Y =ᵐ[storm] V) :
    covariance X Y storm = covariance U V storm := by
  rw [covariance,covariance,integral_congr_ae hx,integral_congr_ae hy]
  apply integral_congr_ae
  filter_upwards [hx,hy] with _ a b
  rw [a,b]

namespace Division

variable (P : Division S C) (Q : Division S D)

theorem mean (T) : (∫ ω, number S C T ω ∂storm) =
    ∑ i, (1-emptyProb S plane (P.cell i) T) := by
  rw [integral_congr_ae (P.ae_sum T)]
  simp only [Finset.sum_apply]
  rw [integral_finsetSum _ (fun i _ => (P.unit_L2 T i).integrable (by norm_num))]
  exact Finset.sum_congr rfl fun i _ => hit_mean S plane_meas (P.meas i) T

theorem cov_count (T) :
    covariance (number S C T) (number S D T) storm =
      ∑ i, ∑ j, K S plane (P.cell i) (Q.cell j) T := by
  rw [cov_ae (P.ae_sum T) (Q.ae_sum T),
    covariance_sum_left (P.unit_L2 T) (memLp_finsetSum' _ (fun j _ => Q.unit_L2 T j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [covariance_sum_right (Q.unit_L2 T) (P.unit_L2 T i)]
  exact Finset.sum_congr rfl fun j _ => hit_covariance S plane_meas (P.meas i) (Q.meas j) T


theorem eq75 (T) : (∫ ω, number S C T ω ∂storm) =
    ∑ i, (1-emptyProb S plane (P.cell i) T) ∧
    variance (number S C T) storm = ∑ i, ∑ j, K S plane (P.cell i) (P.cell j) T := by
  rw [← covariance_self (P.L2 T).aemeasurable]
  exact ⟨P.mean T,P.cov_count P T⟩

include P in
theorem intensity (hb : Bornology.IsBounded C) (hs : C ⊆ plane) (T) :
    (∫ ω, number S C T ω ∂storm) = poseMeasure.real C * density S T := by
  rw [P.mean T,← P.mass hb,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (P.clique i).probability (P.meas i) (hb.subset (P.sub i)) ((P.sub i).trans hs)]
  linarith only [prob_sum S plane_meas (P.meas i) T]

include P Q in
theorem limit_cov_count :
    Tendsto (fun t => covariance (number S C (ENNReal.ofReal t))
      (number S D (ENNReal.ofReal t)) storm) atTop
      (nhds (covariance (number S C ⊤) (number S D ⊤) storm)) := by
  simp_rw [P.cov_count Q]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    K_limit S plane_meas (P.meas i) (Q.meas j)

end Division

theorem count_intensity (S : Scene) (hc : MeasurableSet C) (hb : Bornology.IsBounded C)
    (hs : C ⊆ plane) (T) :
    (∫ ω, number S C T ω ∂storm) = poseMeasure.real C * density S T :=
  (Division.build S hc hb).intensity hb hs T

theorem count_centres (S : Scene) {W : Set Point} (hw : MeasurableSet W)
    (hb : Bornology.IsBounded W) (T) :
    (∫ ω, number S (Icc 0 (2*Real.pi) ×ˢ W) T ω ∂storm) = volume.real W * density S T := by
  rw [count_intensity S (measurableSet_Icc.prod hw) (isCompact_Icc.isBounded.prod hb)
    (fun _ h => ⟨h.1,trivial⟩),poseMeasure,measureReal_prod_prod,measureReal_def,Disk.angle_mass,
    ENNReal.toReal_one,one_mul]

end RsaFormal.ForceFront.Fluctuation
