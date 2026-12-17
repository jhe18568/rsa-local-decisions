import SoftShelteringPoissonRain.DiskDecision.Bounds

/-! # Current guaranteed fractions and the contribution of a fixed early promise -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


open scoped Topology
local notation "P" => Measure.real (law plane)

variable {T a b c C x y : ℝ}

theorem ratio_order (ht : 0 < T) (ha : 0 < a) (hc : 0 < c)
    (hy : y ∈ Icc (c/√T) (C/√T)) (hx : y-x ∈ Icc (a/T) (b/T)) :
    1-x/y ∈ Icc (a/C/√T) (b/c/√T) := by
  have hs := sqrt_pos.mpr ht
  have hp := (div_pos hc hs).trans_le hy.1
  have hf := (div_pos ha ht).trans_le hx.1
  have he (u v : ℝ) : u/T/(v/√T) = u/v/√T := by
    calc
      _ = u/(√T)^2/(v/√T) := by rw [sq_sqrt ht.le]
      _ = _ := by field_simp
  rw [one_sub_div hp.ne',← he,← he]
  exact ⟨div_le_div₀ hf.le hx.1 hp hy.2,
    div_le_div₀ (hf.le.trans hx.2) hx.2 (div_pos hc hs) hy.1⟩

/-- The share missing from each of the three current ratios is itself
of inverse-square-root order. The constants work simultaneously in z. -/
theorem share_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z T, 1 ≤ T →
      1 - P (promised z T) / deficit z T ∈ Icc (c/√T) (C/√T) ∧
      1 - P (promised z T) / P (liveAt z T) ∈ Icc (c/√T) (C/√T) ∧
      1 - deficit z T / P (liveAt z T) ∈ Icc (c/√T) (C/√T) := by
  obtain ⟨c,C,hc,hC,h⟩ := current_bounds
  obtain ⟨a,b,ha,hb,f⟩ := residual_bounds
  refine ⟨a/C,2*b/c,div_pos ha hC,by positivity,fun z T ht => ?_⟩
  have hT := zero_lt_one.trans_le ht
  obtain ⟨hl,hg,hd,hu⟩ := h z T ht
  obtain ⟨hx,hy,_⟩ := f z T ht
  have h₁ : deficit z T ∈ Icc (c/√T) (C/√T) := ⟨hl.trans hg,hd.trans hu⟩
  have h₂ : P (liveAt z T) ∈ Icc (c/√T) (C/√T) := ⟨h₁.1.trans hd,hu⟩
  have hb' : b/T ≤ 2*b/T := div_le_div_of_nonneg_right (by linarith) hT.le
  refine ⟨ratio_order hT ha hc h₁ ⟨hx.1,hx.2.trans hb'⟩,ratio_order hT ha hc h₂ ?_,
    ratio_order hT ha hc h₂ ⟨hy.1,hy.2.trans hb'⟩⟩
  constructor
  · linarith only [hx.1,hd]
  · rw [mul_div_assoc]; linarith only [hx.2,hy.2]

theorem share_limit {f : ℝ → ℝ} (hc : 0 < c)
    (h : ∀ T, 1 ≤ T → 1-f T ∈ Icc (c/√T) (C/√T)) : Tendsto f atTop (𝓝 1) := by
  have hl : Tendsto (fun T : ℝ => 1-C/√T) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := C)).div_atTop tendsto_sqrt_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with T ht
    linarith only [(h T ht).2]
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with T ht
    exact sub_nonneg.mp ((div_nonneg hc.le (sqrt_nonneg _)).trans (h T ht).1)

theorem promised_share (z : Point) :
    Tendsto (fun T => P (promised z T) / deficit z T) atTop (𝓝 1) ∧
    Tendsto (fun T => P (promised z T) / P (liveAt z T)) atTop (𝓝 1) ∧
    Tendsto (fun T => deficit z T / P (liveAt z T)) atTop (𝓝 1) := by
  obtain ⟨c,C,hc,_,h⟩ := share_bounds
  exact ⟨share_limit hc (C := C) fun T ht => (h z T ht).1,
    share_limit hc (C := C) fun T ht => (h z T ht).2.1,
    share_limit hc (C := C) fun T ht => (h z T ht).2.2⟩

/-- Only a positive lower share is claimed for a *fixed* early cut. -/
theorem early_share {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ a : ℝ, 0 < a ∧ ∀ z T, max 1 t₀ ≤ T →
      P (joint z t₀ T) / deficit z T ∈ Icc a 1 := by
  obtain ⟨C,hC,h⟩ := wait_bounds
  obtain ⟨c,hc,g⟩ := h t₀ ht₀
  refine ⟨c/C,div_pos hc hC,fun z T ht => ?_⟩
  obtain ⟨hl,he,hg,hd,hu⟩ := g z T ht
  have hs := sqrt_pos.mpr (zero_lt_one.trans_le (le_of_max_le_left ht))
  have hp := (div_pos hc hs).trans_le hl
  have hv := he.trans hg
  refine ⟨?_,(div_le_one (hp.trans_le hv)).mpr hv⟩
  exact (div_div_div_cancel_right₀ hs.ne' c C).symm.le.trans
    (div_le_div₀ hp.le hl (hp.trans_le hv) (hd.trans hu))

end RsaFormal.ForceFront.DiskDecision
