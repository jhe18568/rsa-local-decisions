import SoftShelteringPoissonRain.DiskDecision.LabelCount

/-! # Selecting the true latest label and passing from label sums to geometric counts -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {n : ℕ} {R : Rule n} {z : Point} {X : Sky} {q : RowT n}

def finish [NeZero n] (q : RowT n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => (q i).2

theorem finish_meas (n : ℕ) [NeZero n] : Measurable (finish (n := n)) := by
  have he : finish (n := n) = Finset.univ.sup' Finset.univ_nonempty
      (fun i (q : RowT n) => (q i).2) := by
    funext q
    rw [Finset.sup'_apply]
    rfl
  rw [he]
  exact Finset.measurable_sup' _ (fun _ _ => (measurable_pi_apply _).snd)

theorem finish_attained [NeZero n] (q : RowT n) : ∃ i, finish q = (q i).2 := by
  obtain ⟨i,_,h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => (q i).2)
  exact ⟨i,h⟩

theorem before_finish [NeZero n] (q : RowT n) (i) : (q i).2 ≤ finish q :=
  Finset.le_sup' (fun j => (q j).2) (Finset.mem_univ _)

theorem Rule.reporting [NeZero n] {F : Query} {s : ℝ} (hl : R.Local z)
    (ht : ∀ q X, R q X → ∀ i, (q i).2 ≤ s)
    (h : ∀ X, RegularRain (arena z) plane X → ∀ q, R q X →
      ∀ m (u : RowT m) (y : Fin m), range q ⊆ range u →
        (∀ i, u i ∈ winnersAt (arena z) X ∧ (u i).2 ≤ s) → coords z u ∈ F m y) :
    R.Records z finish F := by
  intro Y hr q hq
  obtain ⟨j,hj⟩ := finish_attained q
  refine ⟨q j,⟨(hl _ _ hq j).1,(hl _ _ hq j).2,?_⟩,hj⟩
  intro m u y _ hw he
  refine h _ hr q hq _ u y ?_ (fun i => ⟨(hw i).1,(hw i).2.trans (ht _ _ hq j)⟩)
  exact range_subset_iff.mpr fun i => he _ (hl _ _ hq i).1 (hl _ _ hq i).2
    ((before_finish q i).trans_eq hj)

variable {α : Type} {f : RowT n → α} {g : α → ℝ≥0∞} {b : ℝ≥0∞}

theorem tally_by_labels (h : ∀ q, R q X → g (f q) ≤ b) :
    tally R f g X ≤ b * tally R id (fun _ => 1) X := by
  by_contra! hn
  obtain ⟨m,q,hq,hi,hg⟩ := lt_tally.mp hn
  have hh : (∑ _ : Fin m, (1:ℝ≥0∞)) ≤ tally R id (fun _ => 1) X := by
    by_contra! hh
    exact lt_irrefl _ ((lt_tally.mpr ⟨m,q,hq,hi.of_comp,hh⟩) :
      tally R id (fun _ => 1) X < tally R id (fun _ => 1) X)
  apply hg.not_ge
  refine le_trans ?_ (mul_le_mul_right hh b)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (h _ (hq i).2).trans_eq (mul_one b).symm

theorem average_by_labels (hb : b ≠ ⊤) (h : ∀ q X, R q X → g (f q) ≤ b) :
    average R f g ≤ b * number R := by
  unfold number average
  rw [← lintegral_const_mul' _ _ hb]
  exact lintegral_mono fun _ => tally_by_labels fun _ => h _ _

theorem label_price [NeZero n] (hl : R.Local z) :
    number R ≤ moment R finish :=
  number_le hl fun q _ _ => finish_attained q

theorem key_price [NeZero n] (hl : R.Local z) (f : RowT n → α) :
    average R f (fun _ => 1) ≤ moment R finish :=
  le_trans (average_by_labels (b := 1) (by finiteness) fun _ _ _ => le_rfl)
    ((one_mul _).le.trans (label_price hl))

end RsaFormal.ForceFront.DiskDecision
