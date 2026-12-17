import SoftShelteringPoissonRain.Rods.Neighbours

/-! # The exceptional within-gap endpoints are forced hits, while zero slack cannot be used -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {X Y : Sky} {t a b s : ℝ}

def rich (Y : Sky) := ∀ a b : ℝ, a < b → ∃ p ∈ Y, p.1 ∈ strip a b

theorem future_rich (ht : 0 ≤ t) : ∀ᵐ y ∂fresh univ t, rich (raw y) := by
  have he (a b : ℚ) : ∀ᵐ y ∂fresh univ t, (a:ℝ) < b → ∃ p ∈ raw y, p.1 ∈ strip a b := by
    by_cases h : (a:ℝ) < b
    · have hp : 0 < poseMeasure (strip a b) := by
        rw [strip_mass]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr h)
      exact (future_hit (strip_meas _ _) (strip_bounded _ _) (subset_univ _) ht hp).mono
        fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [ae_all_iff.mpr fun a => ae_all_iff.mpr (he a)] with y hy
  intro a b h
  obtain ⟨u,hu,hu'⟩ := exists_rat_btwn h
  obtain ⟨v,hv,hv'⟩ := exists_rat_btwn hu'
  obtain ⟨p,hp,hp'⟩ := hy u v hv
  obtain ⟨hl,hx⟩ := strip_iff.mp hp'
  exact ⟨p,hp,strip_iff.mpr ⟨hl,hu.trans hx.1,hx.2.trans hv'⟩⟩

theorem no_long_window (h : continues t X Y) (hr : rich Y) (hab : a+2 < b) :
    present (X ∪ Y) a b := by
  obtain ⟨p,hp,he⟩ := hr (a+1) (b-1) (by linarith)
  obtain ⟨hl,hu,hv⟩ := strip_iff.mp he
  by_cases hw : won (X ∪ Y) p
  · exact ⟨p,⟨.inr hp,hw⟩,by unfold coord; linarith,by unfold coord; linarith⟩
  rw [rule h.2.2 (.inr hp) hl] at hw
  push Not at hw
  obtain ⟨q,hq,_,hh⟩ := hw
  unfold coord at *
  exact ⟨q,hq,by unfold coord; linarith [abs_lt.mp hh],by unfold coord; linarith [abs_lt.mp hh]⟩

theorem exact_window (h : continues t X Y) (hr : rich Y) (he : b = a+2)
    (hv : voidIn a b (X ∪ Y)) :
    (∃ p ∈ accepted (X ∪ Y), coord p = a) ∧ ∃ p ∈ accepted (X ∪ Y), coord p = b := by
  have hl (p) (hp : p ∈ accepted (X ∪ Y)) : coord p ≤ a ∨ b ≤ coord p :=
    or_iff_not_imp_left.mpr fun hn => le_of_not_gt fun h' => hv p hp ⟨lt_of_not_ge hn,h'⟩
  constructor
  · have hf := local_finite h.2.2 (a-1) a
    obtain ⟨p,hp,hp₁,hp₂⟩ := no_long_window h hr (show a-1+2 < b by linarith)
    have hp' := (hl p hp).resolve_right hp₂.not_ge
    obtain ⟨q,hq,hm⟩ := hf.toFinset.exists_max_image coord
      ⟨p,hf.mem_toFinset.mpr ⟨hp,hp₁.le,hp'⟩⟩
    obtain ⟨hu,h₁,h₂⟩ := hf.mem_toFinset.mp hq
    refine ⟨q,hu,le_antisymm h₂ (le_of_not_gt fun hn => ?_)⟩
    obtain ⟨w,hw,hw₁,hw₂⟩ := no_long_window h hr (show coord q+2 < b by linarith)
    exact hw₁.not_ge (hm w (hf.mem_toFinset.mpr ⟨hw,h₁.trans hw₁.le,
      (hl w hw).resolve_right hw₂.not_ge⟩))
  · have hf := local_finite h.2.2 b (b+1)
    obtain ⟨p,hp,hp₁,hp₂⟩ := no_long_window h hr (show a+2 < b+1 by linarith)
    have hp' := (hl p hp).resolve_left hp₁.not_ge
    obtain ⟨q,hq,hm⟩ := hf.toFinset.exists_min_image coord
      ⟨p,hf.mem_toFinset.mpr ⟨hp,hp',hp₂.le⟩⟩
    obtain ⟨hu,h₁,h₂⟩ := hf.mem_toFinset.mp hq
    refine ⟨q,hu,le_antisymm (le_of_not_gt fun hn => ?_) h₁⟩
    obtain ⟨w,hw,hw₁,hw₂⟩ := no_long_window h hr (show a+2 < coord q by linarith)
    exact hw₂.not_ge (hm w (hf.mem_toFinset.mpr ⟨hw,(hl w hw).resolve_left hw₁.not_ge,
      hw₂.le.trans h₂⟩))

theorem Gap.hits_ends (hg : Gap X a s) (hs : 0 < s) (h : continues t X Y) (hr : rich Y)
    (hy : ∀ p ∈ Y, coord p ≠ a ∧ coord p ≠ a+1 ∧ coord p ≠ a+s ∧ coord p ≠ a+s-1) :
    hit (a+1) (X ∪ Y) ∧ hit (a+s) (X ∪ Y) := by
  have hn (p) (hp : p ∈ accepted (X ∪ Y)) :
      coord p ≠ a ∧ coord p ≠ a+1 ∧ coord p ≠ a+s := by
    rcases hp.1 with he|he
    · have hp' := h.persist.symm.subset ⟨hp,h.1.1 he⟩
      rcases hg.adjacent p hp' with hl|hl <;> exact ⟨by linarith,by linarith,by linarith⟩
    · exact ⟨(hy p he).1,(hy p he).2.1,(hy p he).2.2.1⟩
  obtain ⟨l,hl,hl'⟩ := hg.left
  obtain ⟨r,hr',hr''⟩ := hg.right
  constructor
  · by_contra hm
    have hv : voidIn (a-1) (a+1) (X ∪ Y) := by
      intro p hp he
      have hlt : a < coord p := by
        have hh := separated h.2.2 hp (h.keep hl) (by rintro rfl; linarith [he.1])
        rw [hl',abs_of_pos (sub_pos.mpr he.1)] at hh
        exact lt_of_le_of_ne (by linarith) (hn p hp).1.symm
      exact hm (hit_iff.mpr ⟨p,hp,by linarith,he.2⟩)
    obtain ⟨p,hp,he⟩ := (exact_window h hr (by linarith) hv).2
    exact (hn p hp).2.1 he
  · by_contra hm
    have hv : voidIn (a+s-1) (a+1+s) (X ∪ Y) := by
      intro p hp he
      have hlt : coord p < a+s := by
        have hh := separated h.2.2 (h.keep hr') hp (by rintro rfl; linarith [he.2])
        rw [hr'',abs_of_pos (sub_pos.mpr he.2)] at hh
        exact lt_of_le_of_ne (by linarith) (hn p hp).2.2
      exact hm (hit_iff.mpr ⟨p,hp,he.1,hlt⟩)
    obtain ⟨p,hp,he⟩ := (exact_window h hr (by linarith) hv).1
    exact (hy p (hp.1.resolve_left fun hl => by
      have hp' := h.persist.symm.subset ⟨hp,h.1.1 hl⟩
      rcases hg.adjacent p hp' with he'|he' <;> linarith)).2.2.2 he

end RsaFormal.ForceFront.Rods
