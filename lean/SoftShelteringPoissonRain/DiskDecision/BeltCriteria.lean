import SoftShelteringPoissonRain.DiskDecision.BeltSums

/-! # Uniform bounds for the tilted comparisons from ranks on the joint limiting loci -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {α : Type} {n i : ℕ} {y : Fin n}

def SummableBelts (F : (α → ℝ) → Query) (cost : (α → ℝ) → ℝ≥0∞) :=
  ∀ (i n : ℕ) (y : Fin n), BeltEstimate i y (fun w => F w n y) cost

variable [Fintype α] {K : ℝ → Set (Table (Fin n))} {f : α → Table (Fin n) → ℝ}
    {g : Table (Fin n) → ℝ} {c : α → ℝ}

theorem ordinary_belt (h : Criterion (K (radius i+4)) f c standard) (y : Fin n) :
    BeltEstimate i y (request K f c) costs := by
  obtain ⟨ε,he,C,hC,hb⟩ := h.priced (widthFactor_pos (radius i+4)).le
  refine ⟨ε,he,integralFactor n*C,ENNReal.mul_ne_top (integralFactor_finite n) hC,?_⟩
  intro w hw
  refine ⟨_,h.borel w,fun _ hx hc hs => hx _ hc hs,?_⟩
  intro J hy hj z
  rw [mul_assoc (integralFactor n)]
  exact weighted_standard (h.borel w) hy hj ((hb w (fun a => (hw a).2)).rated J) z

theorem last_belt (h : Criterion (K (radius i+4)) f c (specific y))
    (h' : Criterion (K (radius i+4)) f c bonus) :
    BeltEstimate i y (request K f c) costs := by
  obtain ⟨a,ha,u,hu,he⟩ := h.priced (widthFactor_pos (radius i+4)).le
  obtain ⟨b,hb,v,hv,hf⟩ := h'.priced (widthFactor_pos (radius i+4)).le
  refine ⟨min a b,lt_min ha hb,integralFactor n*(u+v),ENNReal.mul_ne_top
    (integralFactor_finite n) (ENNReal.add_ne_top.mpr ⟨hu,hv⟩),?_⟩
  intro w hw
  refine ⟨_,h.borel w,fun _ hx hc hs => hx _ hc hs,?_⟩
  intro J hy hj z
  rw [mul_assoc (integralFactor n),add_mul]
  exact weighted_late (h.borel w) hy hj ((he w
    (fun a => (hw a).2.trans (min_le_left _ _))).rated J)
    ((hf w (fun a => (hw a).2.trans (min_le_right _ _))).rated J) z

theorem auxiliary_belt (h : WithExtra (K (radius i+4)) f c g) (y : Fin n) :
    BeltEstimate i y (request K (prepend g f) (prepend 0 c)) extraPrice := by
  obtain ⟨v,hv,a,ha,A,hA,h₁⟩ := h.strong (widthFactor_pos (radius i+4)).le
  obtain ⟨b,hb,B,hB,h₂⟩ := h.full.priced (widthFactor_pos (radius i+4)).le
  let ε := min v (min a b)
  refine ⟨ε,lt_min hv (lt_min ha hb),integralFactor n*(A+B),
    ENNReal.mul_ne_top (integralFactor_finite n) (ENNReal.add_ne_top.mpr ⟨hA,hB⟩),?_⟩
  intro w hw
  let u := fun a => w (some a)
  let S := slice (K (radius i+4)) (prepend g f) (prepend 0 c) w
  have he : ε ≤ min a b := min_le_right _ _
  have hp : prepend (w none) u = w := by funext j; cases j <;> rfl
  have hl : S ⊆ slice (extraBand (K (radius i+4)) g v) f c u := by
    rintro x ⟨hx,hx'⟩
    rw [← hp] at hx'
    obtain ⟨hu,hq⟩ := fits_prepend.mp hx'
    rw [sub_zero] at hu
    exact ⟨⟨hx,hu.trans ((hw none).2.trans (min_le_left _ _))⟩,hq⟩
  have hm : MeasurableSet S := h.full.borel _
  have h₃ := h₁ u (fun j => (hw (some j)).2.trans (he.trans (min_le_left _ _)))
  have h₄ := h₂ w (fun j => (hw j).2.trans (he.trans (min_le_right _ _)))
  refine ⟨S,hm,fun _ hx hc hs => hx _ hc hs,?_⟩
  intro J hy hj z
  have h₅ := h₄.rated J
  rw [show costs w = ENNReal.ofReal (w none)*costs u from
    (congrArg costs hp).symm.trans (costs_prepend _ _)] at h₅
  rw [mul_assoc (integralFactor n),extraPrice,← mul_assoc (A+B)]
  exact weighted_extra hm hy hj ((h₃.rated J).mono hl) h₅ (geometric_mean (hw none).1 A B _) z

omit [Fintype α] in
theorem SummableBelts.uniform {F : (α → ℝ) → Query} {cost : (α → ℝ) → ℝ≥0∞}
    (h : SummableBelts F cost) (I : Finset ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ w, Tiny w ε → ∀ i ∈ I,
      ∀ n ≤ capacityAt i, ∀ y : Fin n, PricedAt i y (F w n y) (C*cost w) := by
  let D := (i : ↥I) × (k : Fin (capacityAt i.val+1)) × Fin k.val
  let P := fun (a : D) (e : ℝ) (c : ℝ≥0∞) =>
    ∀ w, Tiny w e → PricedAt a.1.val a.2.2 (F w a.2.1 a.2.2) (c*cost w)
  have hh (d : D) : ∃ e : ℝ, 0 < e ∧ ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ P d e c := h _ _ _
  obtain ⟨ε,hε,C,hC,hc⟩ := finite_constants hh (by
    intro d e c h δ b he hb w hw
    exact (h w (hw.mono he)).mono (mul_le_mul_left hb _))
  exact ⟨ε,hε,C,hC,fun w hw i hi n hn y =>
    hc ⟨⟨i,hi⟩,⟨n,Nat.lt_succ_of_le hn⟩,y⟩ w hw⟩

end RsaFormal.ForceFront.DiskDecision
