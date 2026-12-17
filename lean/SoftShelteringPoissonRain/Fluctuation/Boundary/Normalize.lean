import SoftShelteringPoissonRain.Fluctuation.Boundary.Equivalence

/-! # The zero-frequency normalization with certified positive denominators -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Grid ProbabilityTheory

/-- Defined by the variance density. The normalized statements require
positive age. No Fourier extension or strict positivity is presupposed. -/
def zeroMode (S : Scene) (T) := fluct S T / (density S T * area S ^ 2)

variable {S : Scene} {T : ℝ≥0∞} {d : ℝ}

theorem same_mode (hd : 0 < d) (hr : enclosing S (d/2)) (hT : 0 < T) :
    0 < density S T ∧ 0 ≤ zeroMode S T ∧
      zeroMode S T = Counts.unit S T d / density S T := by
  have hp := density_pos S hT
  refine ⟨hp,div_nonneg (fluct_nonneg S T) (by positivity),?_⟩
  rw [zeroMode,count_series hd hr,div_div,mul_comm (area S ^ 2)]

theorem normalized_limits (S : Scene) (hT : 0 < T) (z : Point) :
    0 < density S T ∧
    Tendsto (fun L => variance (Counts.N S T L z) storm / (density S T * L^2)) atTop
      (nhds (zeroMode S T)) ∧
    Tendsto (fun L => variance (mass S T (Grid.square z L)) storm /
      (density S T * area S^2 * L^2)) atTop (nhds (zeroMode S T)) := by
  refine ⟨density_pos S hT,?_,?_⟩
  · have he : zeroMode S T = fluct S T / area S ^ 2 / density S T := by
      rw [zeroMode,div_div,mul_comm]
    rw [he]
    refine ((count_thermal S T z).div_const (density S T)).congr fun _ => ?_
    rw [Counts.countUnit,div_div,mul_comm]
  · refine ((thermal S T z).div_const (density S T * area S^2)).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hl
    rw [unitVariance,square_real z hl,div_div,mul_comm]

theorem mode_limit (S : Scene) : Tendsto (fun t => zeroMode S (ENNReal.ofReal t))
    atTop (nhds (zeroMode S ⊤)) :=
  (fluct_limit S).div ((density_limit S).mul_const (area S ^ 2))
    (mul_ne_zero (density_pos S ENNReal.zero_lt_top).ne' (pow_ne_zero _ (area_pos S).ne'))

def densityBand (S : Scene) (T : ℝ≥0∞) (d : ℝ) (n : ℕ) : Estimate :=
  let q := voidBand S plane (ground S plane 0) T 0 (d/2) d n
  ⟨max (firstFloor S T) ((1-q.hi)/area S),(1-q.lo)/area S⟩

theorem density_band (hr : enclosing S (d/2)) (hT : 0 < T) (n : ℕ) :
    0 < (densityBand S T d n).lo ∧
    density S T ∈ Icc (densityBand S T d n).lo (densityBand S T d n).hi := by
  have h := (void_valid (one_setup hr 0) T n).2.1
  refine ⟨(first_pos S hT).trans_le (le_max_left _ _),max_le (first_le _ _) ?_,?_⟩
  · rw [density_ratio,theta_eq]
    exact div_le_div_of_nonneg_right (sub_le_sub_left h.2 _) (area_pos S).le
  · rw [density_ratio,theta_eq]
    exact div_le_div_of_nonneg_right (sub_le_sub_left h.1 _) (area_pos S).le

def divide (v p : Estimate) : Estimate := ⟨max 0 v.lo / p.hi,v.hi / p.lo⟩

theorem normalize {v p : Estimate} {x y : ℝ} (hv : x ∈ Icc v.lo v.hi) (hn : 0 ≤ x)
    (hp : y ∈ Icc p.lo p.hi) (hy : 0 < p.lo) :
    x/y ∈ Icc (divide v p).lo (divide v p).hi := by
  have h := hy.trans_le hp.1
  exact ⟨div_le_div₀ hn (max_le hn hv.1) h hp.2,div_le_div₀ (hn.trans hv.2) hv.2 hy hp.1⟩

theorem certified_mode (hr : enclosing S (d/2)) (hT : 0 < T) (n : ℕ) {v : Estimate}
    (hv : fluct S T ∈ Icc v.lo v.hi) :
    let p := densityBand S T d n
    let q := divide v p
    zeroMode S T ∈ Icc (q.lo / area S ^ 2) (q.hi / area S ^ 2) := by
  obtain ⟨hp,he⟩ := density_band hr hT n
  have h := normalize hv (fluct_nonneg _ _) he hp
  rw [zeroMode,← div_div]
  exact ⟨div_le_div_of_nonneg_right h.1 (sq_nonneg _),div_le_div_of_nonneg_right h.2 (sq_nonneg _)⟩

end RsaFormal.ForceFront.Fluctuation
