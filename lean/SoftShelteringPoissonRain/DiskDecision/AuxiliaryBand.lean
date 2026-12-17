import SoftShelteringPoissonRain.DiskDecision.LabelBands

/-! # An extra measurement independent only at the empty contact set -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {ι α : Type} [Fintype ι] [LinearOrder ι] [Fintype α]
  {x : Table ι} {f : α → Table ι → ℝ} {g : Table ι → ℝ}

/-- Only one further rank check, at E empty, is needed. -/
theorem pay_extra (h : rankBudget f standard x)
    (hg : Fintype.card α + 1 ≤ rowRank (range (fun i => grad (prepend g f i) x))) :
    rankBudget (prepend g f) weight x := by
  intro E he
  rw [Fintype.card_option]
  rcases E.eq_empty_or_nonempty with hz|hn
  · subst E
    have hu : weight (∅ : Edges ι) = 0 := by simp [weight,heads]
    rw [hu,add_zero]
    exact hg.trans (rank_mono subset_union_left)
  · have h' := h E he
    rw [standard,bonus_pos hn] at h'
    rw [prepend_grad,insert_union]
    exact le_trans (by omega) (h'.trans (rank_mono (subset_insert _ _)))

variable {k : ℕ} [NeZero k] {K : Loci k} {F : α → Table (Fin k) → ℝ}
  {G : Table (Fin k) → ℝ} {c : α → ℝ}

theorem rank_moment_extra (hc : ∀ n l, IsClosed (K n l))
    (hs : ∀ n l, ∀ x ∈ K n l, Spaced x → ∀ a, ContDiffAt ℝ 1 (onLabels l F a) x)
    (he : ∀ n l, ∀ x ∈ K n l, Spaced x → ContDiffAt ℝ 1 (fun u => G (u ∘ l)) x)
    (hr : ∀ n l, ∀ x ∈ K n l, Spaced x → G (x ∘ l) = 0 → (∀ i, F i (x ∘ l) = c i) →
      rankBudget (onLabels l F) standard x ∧
      Fintype.card α + 1 ≤ rowRank (range (fun i =>
        grad (onLabels l (prepend G F) i) x))) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ w, Tiny w ε → ∀ u ∈ Icc (0:ℝ) ε, ∀ z (R : Rule k),
      R.Band z K (prepend G F) (prepend 0 c) (prepend u w) →
      moment R finish ≤ ENNReal.ofReal (C * (∏ i, w i) * √u) := by
  have h : SummableBelts (testLabels K (prepend G F) (prepend 0 c)) extraPrice := by
    intro d n y
    apply BeltEstimate.iUnion (ι := Fin k → Fin n)
    intro l
    have hl : onLabels l (prepend G F) = prepend (fun x => G (x ∘ l)) (onLabels l F) := by
      funext i x; cases i <;> rfl
    rw [hl]
    apply auxiliary_belt
    refine ⟨completed_compact hc l _,fun _ hx => hs _ l _ hx.2.2 hx.2.1,
      fun _ hx => he _ l _ hx.2.2 hx.2.1,?_⟩
    intro x hx hh h'
    obtain ⟨h₁,h₂⟩ := hr _ _ x hx.2.2 hx.2.1 hh h'
    rw [hl] at h₂
    exact ⟨(show Spaced x from hx.2.1).injective,h₁,pay_extra h₁ h₂⟩
  obtain ⟨ε,C,hε,hC,hb⟩ := h.real_moment extra_finite k
  refine ⟨ε,C,hε,hC,fun w hw u hu z R hR => ?_⟩
  have hx := hb _ (hw.cons hu) _ _ hR.1 hR.2.1 hR.report
  have hu' : extraPrice (prepend u w) = costs w * ENNReal.ofReal (√u) := rfl
  rw [hu',ENNReal.toReal_mul,ENNReal.toReal_ofReal (sqrt_nonneg _),width_product hw,← mul_assoc] at hx
  exact hx

end RsaFormal.ForceFront.DiskDecision
