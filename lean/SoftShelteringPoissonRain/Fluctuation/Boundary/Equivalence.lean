import SoftShelteringPoissonRain.Fluctuation.Boundary.Layer

/-! # Matching the two thermodynamic variances for arbitrary real side lengths -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open ProbabilityTheory Grid

variable {S : Scene} {d L t : ℝ} {m : ℕ}

theorem surface (hd : 0 < d) (hr : enclosing S (d/2)) (hm : start S d t m)
    (hL : d < L) (z T) :
    |area S ^ 2 * Counts.countUnit S T L z - unitVariance S T (Grid.square z L)| ≤
      12*d*Edge.rowBudget d m/L := by
  have hp := hd.trans hL
  rw [Counts.countUnit,unitVariance,square_real _ hp,← mul_div_assoc,← sub_div,abs_div,
    abs_of_nonneg (sq_nonneg L)]
  exact (div_le_div_of_nonneg_right (Edge.compare hd hr hm hL z T) (sq_nonneg L)).trans_eq
    (by field_simp)

theorem edge_uniform (S : Scene) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ z T,
      |area S ^ 2 * Counts.countUnit S T L z - fluct S T| < ε := by
  obtain ⟨r,h₁,h₂⟩ := exists_radius S
  have hd : 0 < 2*r := by positivity
  have hr : enclosing S (2*r/2) := by rwa [mul_div_cancel_left₀ _ (by norm_num)]
  obtain ⟨t,m,hm⟩ := start_exists hd hr
  have h : Tendsto (fun L : ℝ => 12*(2*r)*Edge.rowBudget (2*r) m/L) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_gt_atTop (2*r),square_uniform S (half_pos he),
    h.eventually (gt_mem_nhds (half_pos he))] with L hL hq ht z T
  exact (abs_sub_le _ _ _).trans_lt
    ((add_lt_add ((surface hd hr hm hL z T).trans_lt ht) (hq z T)).trans_eq (add_halves ε))

theorem count_thermal (S : Scene) (T : ℝ≥0∞) (z : Point) :
    Tendsto (fun L => Counts.countUnit S T L z) atTop (nhds (fluct S T / area S ^ 2)) := by
  have h : Tendsto (fun L => area S ^ 2 * Counts.countUnit S T L z) atTop (nhds (fluct S T)) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    simpa only [Real.dist_eq] using (edge_uniform S he).mono fun _ h => h z T
  exact (h.div_const (area S ^ 2)).congr (fun L =>
    mul_div_cancel_left₀ _ (pow_ne_zero 2 (area_pos S).ne'))

theorem count_series (hd : 0 < d) (hr : enclosing S (d/2)) (T) :
    Counts.unit S T d = fluct S T / area S ^ 2 := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)*d) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hd
  exact tendsto_nhds_unique (Counts.large_limit hd hr T 0) ((count_thermal S T 0).comp h)

theorem count_series_saturation (hd : 0 < d) (hr : enclosing S (d/2)) :
    Tendsto (fun t => Counts.unit S (ENNReal.ofReal t) d) atTop (nhds (Counts.unit S ⊤ d)) := by
  simp_rw [count_series hd hr]
  exact (fluct_limit S).div_const _

end RsaFormal.ForceFront.Fluctuation
