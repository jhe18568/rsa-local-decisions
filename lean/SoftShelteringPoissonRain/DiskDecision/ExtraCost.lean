import SoftShelteringPoissonRain.DiskDecision.Tested

/-! # Retaining a half power of the auxiliary width in every observation bin -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {n : ℕ} {α : Type} [Fintype α]
  {K : Set (Table (Fin n))} {f : α → Table (Fin n) → ℝ} {c : α → ℝ}
  {g : Table (Fin n) → ℝ}

theorem geometric_mean {s : ℝ} (hs : 0 ≤ s) (A B u : ℝ≥0∞) :
    A*u * (B*(ENNReal.ofReal s * u)) ≤ ((A+B)*u*ENNReal.ofReal (√s))^2 := by
  have he : ENNReal.ofReal (√s) ^ 2 = ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_pow (sqrt_nonneg _),sq_sqrt hs]
  have hh : A*B ≤ (A+B)^2 := by rw [sq]; exact mul_le_mul' le_self_add le_add_self
  rw [mul_pow,he,mul_pow]
  exact le_trans (le_of_eq (show A*u * (B*(ENNReal.ofReal s * u)) =
    A*B*u^2*ENNReal.ofReal s by rw [sq]; ac_rfl))
      (mul_le_mul_left (mul_le_mul_left hh _) _)

theorem WithExtra.local_bound (h : WithExtra K f c g) (R : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (w : α → ℝ), (∀ i, w i ≤ ε) → ∀ s ∈ Icc (0:ℝ) ε, ∀ y,
      Tested R y (slice K (prepend g f) (prepend 0 c) (prepend s w))
        (C*costs w*ENNReal.ofReal (√s)) := by
  obtain ⟨v,hv,a,ha,A,hA,h₁⟩ := h.strong (widthFactor_pos (R+4)).le
  obtain ⟨b,hb,B,hB,h₂⟩ := h.full.priced (widthFactor_pos (R+4)).le
  let ε := min v (min a b)
  refine ⟨ε,lt_min hv (lt_min ha hb),overhead n*(A+B),
    ENNReal.mul_ne_top (overhead_finite n) (ENNReal.add_ne_top.mpr ⟨hA,hB⟩),?_⟩
  intro w hw s hs y
  let S := slice K (prepend g f) (prepend 0 c) (prepend s w)
  have hl : S ⊆ slice (extraBand K g v) f c w := by
    rintro x ⟨hx,hx'⟩
    obtain ⟨hu,hq⟩ := fits_prepend.mp hx'
    rw [sub_zero] at hu
    exact ⟨⟨hx,hu.trans (hs.2.trans (min_le_left _ _))⟩,hq⟩
  have hm : MeasurableSet S := h.full.borel _
  have he : ε ≤ min a b := min_le_right _ _
  have h₃ := h₁ w (fun i => (hw i).trans (he.trans (min_le_left _ _)))
  have h₄ := h₂ (prepend s w) (by
    rintro (_|i)
    · exact hs.2.trans (he.trans (min_le_right _ _))
    · exact (hw i).trans (he.trans (min_le_right _ _)))
  refine ⟨S,hm,fun _ hx _ _ => hx,?_⟩
  intro J hy _ z m T
  have h₅ := h₄.rated J
  rw [costs_prepend] at h₅
  rw [mul_assoc (overhead n) (A+B),mul_assoc (overhead n)]
  exact batch_extra hm hy ((h₃.rated J).mono hl) h₅ (geometric_mean hs.1 A B _) _ _ _

end RsaFormal.ForceFront.DiskDecision
