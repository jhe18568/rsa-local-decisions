import SoftShelteringPoissonRain.Fluctuation.Counts.Price

/-! # Prefix truncation for counts uniformly over square sizes -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Grid

namespace Counts
variable {S : Scene} {d ε : ℝ} (P : Division S (poses 0 d))

def seriesEstimate (m : ℕ) (T : ℝ≥0∞) (n) (w) :=
  estimator P m w (fun i a b => (readPrices P T n i a b).mid)

theorem precision (hd : 0 < d) (hr : enclosing S (d/2)) (he : 0 < ε) :
    ∃ m : ℕ, ∀ T : ℝ≥0∞, ∀ᶠ n in atTop, ∀ w, (∀ i, w i ∈ Icc (0:ℝ) 1) →
      |seriesEstimate P m T n w - weighted S T d w| < ε := by
  obtain ⟨t,m₀,hm⟩ := start_exists hd hr
  have ht := (R_limit.const_mul (P.pieces^2)).div_const (d^2)
  rw [mul_zero,zero_div] at ht
  obtain ⟨m,h₁,h₂⟩ := ((eventually_ge_atTop m₀).and
    (ht.eventually (gt_mem_nhds (show 0 < ε/2 by positivity)))).exists
  have hn : Tendsto (nearBudget P m) (nhds 0) (nhds 0) := by
    have hc : Continuous (nearBudget P m) := by unfold nearBudget; fun_prop
    simpa [nearBudget] using hc.tendsto 0
  obtain ⟨η,hη,h₃⟩ := (eventually_mem_nhdsWithin.and ((hn.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))).eventually
    (gt_mem_nhds (show 0 < ε/2 by positivity)))).exists
  have hη' : 0 < η := hη
  refine ⟨m,fun T => ?_⟩
  filter_upwards [price_valid P hd hr T m hη'] with n h w hw
  exact (lattice_cost P hd hr (hm.more h₁) hw (readPrices P T n) h).trans_lt
    ((add_lt_add h₃ h₂).trans_eq (add_halves ε))

theorem at_all_sizes (hd : 0 < d) (hr : enclosing S (d/2)) (he : 0 < ε) :
    ∃ m : ℕ, ∀ T : ℝ≥0∞, ∀ᶠ n in atTop,
      |seriesEstimate P m T n (fun _ => 1) - unit S T d| < ε ∧
      ∀ (k : ℕ) (z : Point),
        |seriesEstimate P m T n (weight k) - countUnit S T (k*d) z| < ε := by
  obtain ⟨m,h⟩ := precision P hd hr he
  refine ⟨m,fun T => ?_⟩
  filter_upwards [h T] with n hn
  refine ⟨by rw [← weighted_one]; exact hn _ fun _ => ⟨zero_le_one,le_rfl⟩,fun k z => ?_⟩
  rw [finite_formula S T hd z k]
  exact hn _ (weight_unit _)

end Counts

end RsaFormal.ForceFront.Fluctuation
