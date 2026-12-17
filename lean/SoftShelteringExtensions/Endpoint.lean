import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open Set MeasureTheory Topology Filter
open scoped ENNReal NNReal Real Pointwise

namespace RsaFormal.SoftSheltering.Extensions

/-- Entire exponential integral in the usual Rényi parking kernel. -/
def stripRenyiD (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, (1-Real.exp (-s))/s

theorem stripDInterval (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => (1-Real.exp (-s))/s) volume a b := by
  let f : ℝ → ℝ := fun s => 1-Real.exp (-s)
  have hc : Continuous (dslope f 0) := by
    rw [← continuousOn_univ, continuousOn_dslope Filter.univ_mem]
    constructor <;> dsimp [f] <;> fun_prop
  apply (hc.intervalIntegrable a b).congr_ae
  apply ae_restrict_of_ae
  filter_upwards [volume.ae_ne (0:ℝ)] with x hx
  simp [dslope_of_ne f hx,slope_def_field,f]

theorem stripRenyiD_continuous : Continuous stripRenyiD :=
  intervalIntegral.continuous_primitive stripDInterval 0

theorem stripD_mono {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) : stripRenyiD s ≤ stripRenyiD t := by
  apply intervalIntegral.integral_mono_interval le_rfl hs ht _ (stripDInterval 0 t)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hx.1]))) hx.1.le

end RsaFormal.SoftSheltering.Extensions
