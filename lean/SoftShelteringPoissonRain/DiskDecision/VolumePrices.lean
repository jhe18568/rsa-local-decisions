import SoftShelteringPoissonRain.DiskDecision.DoubleMarks

/-! # Explicit width products after integrating the entire rain and summing labels -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

def eventCost (F : Query) (z : Point) := storm.real {ω | possibleReport F z (raw ω)}

variable {α : Type} {F : (α → ℝ) → Query} {B : (α → ℝ) → ℝ≥0∞}
  {a b h u ε : ℝ}

theorem Estimable.real (h : Estimable F B) (hb : ∀ w, B w ≠ ⊤) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ w, Tiny w ε → ∀ z,
      eventCost (F w) z ≤ C * (B w).toReal := by
  obtain ⟨ε,hε,C,hC,hh⟩ := h.all_bins
  refine ⟨ε,C.toReal+1,hε,by positivity,?_⟩
  intro w hw z
  have ht := (hh w hw z).1
  have he' := ENNReal.toReal_mono (ENNReal.mul_ne_top hC (hb w)) ht
  rw [ENNReal.toReal_mul] at he'
  exact he'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    ENNReal.toReal_nonneg)

theorem costs_finite [Fintype α] (w : α → ℝ) : costs w ≠ ⊤ :=
  ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

theorem extra_finite [Fintype α] (w : Option α → ℝ) : extraPrice w ≠ ⊤ :=
  ENNReal.mul_ne_top (costs_finite _) ENNReal.ofReal_ne_top

theorem costs_widths2 (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (costs (widths2 a b)).toReal = a*b := by
  rw [widths2,costs_prepend,costs_one,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal hb]

theorem costs_widths3 (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 ≤ h) :
    (costs (widths3 a b h)).toReal = a*(b*h) := by
  rw [widths3,costs_prepend,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha,
    costs_widths2 hb hh]

theorem extra_widths3 (hb : 0 ≤ b) (hh : 0 ≤ h) (a) :
    (extraPrice (widths3 a b h)).toReal = b*h*√a := by
  change (costs (widths2 b h)*ENNReal.ofReal (√a)).toReal = _
  rw [ENNReal.toReal_mul,costs_widths2 hb hh,ENNReal.toReal_ofReal (sqrt_nonneg _)]

theorem extra_widths4 (hb : 0 ≤ b) (hu : 0 ≤ u) (hh : 0 ≤ h) (a) :
    (extraPrice (widths4 a b u h)).toReal = b*(u*h)*√a := by
  change (costs (widths3 b u h)*ENNReal.ofReal (√a)).toReal = _
  rw [ENNReal.toReal_mul,costs_widths3 hb hu hh,ENNReal.toReal_ofReal (sqrt_nonneg _)]

theorem tiny_two (ha : a ∈ Icc 0 ε) (hb : b ∈ Icc 0 ε) : Tiny (widths2 a b) ε :=
  Tiny.cons (w := oneRow b) (fun _ => hb) ha

theorem tiny_three (ha : a ∈ Icc 0 ε) (hb : b ∈ Icc 0 ε) (hh : h ∈ Icc 0 ε) :
    Tiny (widths3 a b h) ε :=
  (tiny_two hb hh).cons ha

theorem tiny_four (ha : a ∈ Icc 0 ε) (hb : b ∈ Icc 0 ε) (hu : u ∈ Icc 0 ε)
    (hh : h ∈ Icc 0 ε) : Tiny (widths4 a b u h) ε :=
  (tiny_three hb hu hh).cons ha

theorem union_halves {A : ℕ → Set Sample} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ k, storm.real (A k)*2^k ≤ C) :
    storm.real (⋃ k, A k) ≤ 2*C := by
  have he (k) : storm (A k)*2^k ≤ ENNReal.ofReal C := by
    have hh := ENNReal.ofReal_le_ofReal (h k)
    rwa [measureReal_def,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat] at hh
  have ht := bins_union 0 he
  simp only [zero_add,pow_zero,mul_one] at ht
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,mul_comm]
  exact ht

theorem cost_mono {S U : Set Sample} (h : S ≤ᵐ[storm] U) : storm.real S ≤ storm.real U :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

end RsaFormal.ForceFront.DiskDecision
