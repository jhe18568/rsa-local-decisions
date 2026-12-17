import SoftShelteringPoissonRain.Fluctuation.Counts.Overlap

/-! # The cell-count thermodynamic limit via dominated convergence on counting measure -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Grid

namespace Counts

variable {S : Scene} {d : ℝ}

theorem integral_sites {f : Site → ℝ} (hf : Summable (fun i => |f i|)) :
    (∫ i, f i ∂Measure.count) = ∑' i, f i := by
  have hi : Integrable f Measure.count :=
    integrable_count_iff.mpr (by simpa only [Real.norm_eq_abs] using hf)
  rw [integral_countable hi]
  simp [measureReal_def]

theorem large_limit (hd : 0 < d) (hr : enclosing S (d/2)) (T z) :
    Tendsto (fun n : ℕ => countUnit S T (n*d) z) atTop (nhds (unit S T d)) := by
  let f := cellCov S T d
  have hi : Summable (fun i => |f i|) := absolute hd hr T
  have hfg (n i) : |weight n i * f i| ≤ |f i| := by
    rw [abs_mul,abs_of_nonneg (weight_unit n i).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (weight_unit _ _).2
  have hw (n) : Summable fun i => |weight n i * f i| :=
    hi.of_nonneg_of_le (fun _ => abs_nonneg _) (hfg n)
  have h := tendsto_integral_of_dominated_convergence (μ := (Measure.count : Measure Site))
    (F := fun n i => weight n i * f i) (f := f) (fun i => |f i|)
    (fun _ => (measurable_of_countable _).aestronglyMeasurable)
    (integrable_count_iff.mpr (by simpa using hi))
    (fun n => Eventually.of_forall fun i => by rw [Real.norm_eq_abs]; exact hfg n i)
    (Eventually.of_forall fun i => by simpa using (weight_limit i).mul_const (f i))
  simp_rw [integral_sites hi,integral_sites (hw _)] at h
  simp_rw [finite_formula S T hd z]
  exact h.div_const _

end Counts

end RsaFormal.ForceFront.Fluctuation
