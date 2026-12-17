import SoftShelteringPoissonRain.DiskDecision.Moment

/-! # Local time moments with no positional tests, for the large-width regime -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


def noTest (_ : Empty → ℝ) : Query := fun _ _ => univ

theorem spaced_closed {n} : IsClosed {x : Table (Fin n) | Spaced x} := by
  apply closed_all
  intro i
  apply closed_all
  intro j
  exact closed_imp (isClosed_le continuous_const
    (dist_cont (continuous_apply i) (continuous_apply j)))

theorem noTest_ok : Estimable noTest costs := by
  intro R n y
  let K := fun r => configs (ι := Fin n) r ∩ {x | Spaced x}
  let f : Empty → Table (Fin n) → ℝ := Empty.elim
  let w : Empty → ℝ := Empty.elim
  have h : Criterion (K (R+4)) f w standard := by
    refine ⟨(configs_compact _).inter_right spaced_closed,
      fun _ _ i => Empty.elim i,fun x hx _ => ⟨(show Spaced x from hx.2).injective,?_⟩⟩
    intro E he
    refine le_trans ?_ (rank_mono subset_union_right)
    rw [Fintype.card_eq_zero,zero_add]
    exact le_trans (Nat.add_le_add_left (min_le_min_left _ (by decide : 1 ≤ 3)) _)
      (contact_rank he)
  obtain ⟨ε,he,C,hC,hh⟩ := price_request h y
  refine ⟨ε,he,C,hC,fun u hu => (hh u hu).mono ?_ le_rfl⟩
  exact fun _ _ _ _ r hc hd => ⟨⟨hc,hd⟩,fun i => Empty.elim i⟩

theorem local_moment (n) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (z : Point) (R : Rule n) (t : RowT n → ℝ),
      R.Borel → R.Local z → Measurable t → (∀ q X, R q X → ∃ i, t q = (q i).2) →
        moment R t ≤ C := by
  obtain ⟨ε,_,C,hC,hh⟩ := noTest_ok.moment_bound n
  let w : Empty → ℝ := Empty.elim
  have hw : Tiny w ε := fun i => Empty.elim i
  refine ⟨C,hC,fun z R t hr hl ht hu => ?_⟩
  have he : R.Records z t (noTest w) := by
    intro X _ q hq
    obtain ⟨i,hi⟩ := hu _ _ hq
    exact ⟨q i,⟨(hl _ _ hq i).1,(hl _ _ hq i).2,fun _ _ _ _ _ => trivial⟩,hi⟩
  simpa [costs] using hh _ hw z R t hr hl ht he

theorem extend_linear {I : Type} {f : ℝ → I → ℝ≥0∞}
    (h : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ v ∈ Icc (0:ℝ) δ, ∀ i, f v i ≤ C * ENNReal.ofReal v)
    (hu : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ v, 0 ≤ v → ∀ i, f v i ≤ D) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ v, 0 ≤ v → ∀ i, f v i ≤ C * ENNReal.ofReal v := by
  obtain ⟨δ,hd,C,hC,hb⟩ := h
  obtain ⟨D,hD,hg⟩ := hu
  have hp := ENNReal.ofReal_pos.mpr hd
  refine ⟨C + D / ENNReal.ofReal δ,ENNReal.add_ne_top.mpr
    ⟨hC,ENNReal.div_ne_top hD hp.ne'⟩,fun v hv i => ?_⟩
  rw [add_mul]
  rcases le_total v δ with hl|hl
  · exact (hb v ⟨hv,hl⟩ i).trans le_self_add
  · refine (hg v hv i).trans (le_add_left (le_trans ?_ (mul_le_mul_right
      (ENNReal.ofReal_le_ofReal hl) _)))
    exact (ENNReal.div_mul_cancel hp.ne' ENNReal.ofReal_ne_top).symm.le

end RsaFormal.ForceFront.DiskDecision
