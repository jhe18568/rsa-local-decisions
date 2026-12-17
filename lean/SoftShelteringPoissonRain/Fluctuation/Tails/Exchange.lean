import SoftShelteringPoissonRain.Fluctuation.Tails.Saturation

/-! # Convergence in L¹ of the actual two-point covariance kernels -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Grid

def fluct (S : Scene) (T : ℝ≥0∞) := ∫ h, kernel S T h

def discrepancy (S : Scene) (t : ℝ) (h : Point) :=
  |kernel S (ENNReal.ofReal t) h - kernel S ⊤ h|

theorem discrepancy_int (S : Scene) (t) : Integrable (discrepancy S t) :=
  ((kernel_integrable _ _).sub (kernel_integrable _ _)).abs

theorem near_limit (S : Scene) (b : ℝ) :
    Tendsto (fun t => ∫ h in near b, discrepancy S t h) atTop (nhds 0) := by
  have he (h) : Tendsto (fun t => discrepancy S t h) atTop (nhds 0) := by
    simpa [discrepancy] using ((kernel_limit S h).sub (tendsto_const_nhds (x := kernel S ⊤ h))).abs
  have hb (t) (h) : ‖discrepancy S t h‖ ≤ 1/2 := by
    rw [discrepancy,Real.norm_eq_abs,abs_abs]
    exact (abs_sub _ _).trans (by linarith only [kernel_abs S (ENNReal.ofReal t) h,kernel_abs S ⊤ h])
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (near b)) (F := discrepancy S) (f := fun _ => 0)
    (fun _ => 1/2) (Eventually.of_forall fun t =>
      (discrepancy_int S t).integrableOn.aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall (hb t))
    (integrableOn_const (near_finite _)) (Eventually.of_forall he)

theorem away_discrepancy (S : Scene) (t d m) : (∫ h in exterior d m, discrepancy S t h) ≤
    tail S (ENNReal.ofReal t) d m + tail S ⊤ d m := by
  rw [tail,tail,← integral_add (kernel_integrable _ _).abs.integrableOn
    (kernel_integrable _ _).abs.integrableOn]
  exact integral_mono (discrepancy_int _ _).integrableOn
    ((kernel_integrable _ _).abs.integrableOn.add (kernel_integrable _ _).abs.integrableOn)
    (fun _ => abs_sub _ _)

theorem L1_limit (S : Scene) :
    Tendsto (fun t => ∫ h, discrepancy S t h) atTop (nhds 0) := by
  obtain ⟨r,hr,h⟩ := exists_radius S
  let d := 2*r
  have hd : 0 < d := by unfold d; positivity
  have he : enclosing S (d/2) := by unfold d; rwa [mul_div_cancel_left₀ _ (by norm_num)]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m,hm⟩ := (uniform_tail hd he (show 0 < ε/3 by positivity)).exists
  filter_upwards [(near_limit S (radius d m)).eventually
    (gt_mem_nhds (show 0 < ε/3 by positivity))] with t ht
  have hn : 0 ≤ ∫ h, discrepancy S t h := integral_nonneg fun _ => abs_nonneg _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hn,← integral_add_compl (near_meas (radius d m))
    (discrepancy_int S t)]
  change _ + (∫ h in exterior d m, discrepancy S t h) < ε
  change (∫ h in near (radius d m), discrepancy S t h) < ε/3 at ht
  linarith only [ht,away_discrepancy S t d m,hm (ENNReal.ofReal t),hm ⊤]

theorem fluct_limit (S : Scene) : Tendsto (fun t => fluct S (ENNReal.ofReal t)) atTop
    (nhds (fluct S ⊤)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(L1_limit S).eventually (gt_mem_nhds hε)] with t ht
  rw [fluct,fluct,Real.dist_eq,← integral_sub (kernel_integrable _ _) (kernel_integrable _ _)]
  exact abs_integral_le_integral_abs.trans_lt ht

end RsaFormal.ForceFront.Fluctuation
