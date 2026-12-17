import SoftShelteringPoissonRain.Fluctuation.Area.Bias

/-! # Large square limit, uniformity over time, and joint saturation limit -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Grid ProbabilityTheory

theorem square_uniform (S : Scene) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ z T, |unitVariance S T (square z L) - fluct S T| < ε := by
  obtain ⟨r,hr,h⟩ := exists_radius S
  have hd : 0 < 2*r := by positivity
  have hr' : enclosing S (2*r/2) := by rwa [mul_div_cancel_left₀ _ (by norm_num)]
  obtain ⟨m,hm⟩ := (uniform_tail hd hr' (show 0 < ε/2 by positivity)).exists
  have ht : Tendsto (fun L : ℝ => (radius (2*r) m)^3/L) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually
    (gt_mem_nhds (show 0 < ε/2 by positivity))] with L hL hl z T
  exact (square_bias S T z hd m hL).trans_lt
    ((add_lt_add hl (hm T)).trans_eq (add_halves ε))

theorem thermal (S : Scene) (T : ℝ≥0∞) (z : Point) :
    Tendsto (fun L => unitVariance S T (square z L)) atTop (nhds (fluct S T)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  simpa only [Real.dist_eq] using (square_uniform S hε).mono fun _ h => h z T

theorem fluct_nonneg (S : Scene) (T : ℝ≥0∞) : 0 ≤ fluct S T :=
  ge_of_tendsto (thermal S T 0) (Eventually.of_forall fun _ =>
    div_nonneg (variance_nonneg _ _) measureReal_nonneg)

theorem thermal_joint (S : Scene) (z : Point) :
    Tendsto (fun q : ℝ × ℝ => unitVariance S (ENNReal.ofReal q.1) (square z q.2))
      atTop (nhds (fluct S ⊤)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht := Metric.tendsto_nhds.mp (fluct_limit S) (ε/2) (by positivity)
  have hl := square_uniform S (show 0 < ε/2 by positivity)
  obtain ⟨t,ha⟩ := eventually_atTop.1 ht
  obtain ⟨L,hb⟩ := eventually_atTop.1 hl
  filter_upwards [eventually_ge_atTop (t,L)] with q hq
  have ht := ha q.1 hq.1
  have hl := hb q.2 hq.2
  rw [Real.dist_eq] at ht ⊢
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add (hl z _) ht).trans_eq (add_halves ε))

theorem fraction_limit (S : Scene) (T) (z : Point) :
    Tendsto (fun L => variance (fraction S T (square z L)) storm) atTop (nhds 0) := by
  have h := (thermal S T z).div_atTop (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0))
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hl
  rw [fraction_variance,square_real z hl]

theorem time_unit (S : Scene) {W : Set Point} (hw : MeasurableSet W) (hp : 0 < volume.real W) :
    Tendsto (fun t => unitVariance S (ENNReal.ofReal t) W) atTop
      (nhds (unitVariance S ⊤ W)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [(L1_limit S).eventually (gt_mem_nhds he)] with t ht
  rw [Real.dist_eq]
  exact (time_uniform _ _ hw hp).trans_lt ht

end RsaFormal.ForceFront.Fluctuation
