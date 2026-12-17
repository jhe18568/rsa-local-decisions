import SoftShelteringPoissonRain.Fluctuation.Checks.Pattern

/-! # Ordinary nine-cell survival strictly underestimates the existential test -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Grid
namespace Naive
variable {S : Scene} {t : ℝ} {X : Sky}

theorem populated (hs : S.K = Disk.K) (hx : Causal S X) (h : pattern t X)
    {D : Set Pose} (hd : D = west ∨ D = east) :
    ∃ p ∈ winnersAt S (X ∩ (nine ×ˢ Ioo 0 t)), p.1 ∈ D := by
  have hh : ¬vacant D 0 t X := hd.elim (fun e => e.symm ▸ h.2.1) (fun e => e.symm ▸ h.2.2)
  have hi : D ⊆ nine := hd.elim (fun e => e.symm ▸ boxes.1) (fun e => e.symm ▸ boxes.2.1)
  unfold vacant at hh
  push Not at hh
  obtain ⟨p,hp,hp'⟩ := hh
  let Y := X ∩ (nine ×ˢ Ioo 0 t)
  have hw : p ∈ Y := ⟨hp,hi hp'.1,hp'.2⟩
  by_cases he : chosen S Y p
  · exact ⟨p,⟨hw,he⟩,hp'.1⟩
  rw [decision (hx.sub inter_subset_left) hw] at he
  push Not at he
  obtain ⟨q,hq,hc,he⟩ := he
  refine ⟨q,⟨hq,he⟩,?_⟩
  have hq' : q.1 ∈ west ∪ east := by_contra fun hn => h.1 q hq.1 ⟨⟨hq.2.1,hn⟩,hq.2.2⟩
  have hlt := (Disk.collision hs _ _).mp hc.2
  rcases hd with rfl|rfl
  · exact hq'.resolve_right fun he => (horizontal hp'.1 he).not_ge hlt.le
  · exact hq'.resolve_left fun he => (horizontal he hp'.1).not_ge
      ((euclid_sym _ _).trans_le hlt.le)

theorem different (hs : S.K = Disk.K) (hx : Causal S X) (h : pattern t X) :
    Test.bad S nine centreCell t X ∧ ¬Test.ordinary S nine centreCell t X := by
  constructor
  · refine ⟨∅,empty_subset _,finite_empty,empty_subset _,by simp,?_,?_⟩
    · exact fun p hp he => (h.1 p hp ⟨boxes.2.2 he.1,he.2⟩).elim
    · have he : Positive.residual S centreCell ∅ = centreCell := by ext; simp [Positive.residual]
      have hm := cell_mass 0 0 (d := 1) (by norm_num)
      rw [cell,centre_zero] at hm
      rw [he,hm]; norm_num
  · obtain ⟨p,hp,h₁⟩ := populated hs hx h (.inl rfl)
    obtain ⟨q,hq,h₂⟩ := populated hs hx h (.inr rfl)
    have hz : Positive.residual S centreCell (winnersAt S (X ∩ (nine ×ˢ Ioo 0 t))) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x he => ?_
      exact (block hs h₁ h₂ he.1).elim (he.2 p hp) (he.2 q hq)
    rw [Test.ordinary,hz,measure_empty]; exact lt_irrefl _

/-- This is a strict difference of probabilities, for each positive
cutoff, not just a pair of carefully placed deterministic disks. -/
theorem ordinary_lt (hs : S.K = Disk.K) (ht : 0 < t) :
    storm {ω | Test.ordinary S nine centreCell t (raw ω)} < risk S 1 t := by
  let A := {ω | Test.ordinary S nine centreCell t (raw ω)}
  let H := {ω | pattern t (raw ω)}
  have h : storm (A ∪ H) ≤ risk S 1 t := by
    apply measure_mono_ae
    filter_upwards [regular S MeasurableSet.univ,aligned base] with ω hw ha h'
    exact h'.elim
      (Test.ordinary_bad (poses_bounded _ _) (boxes.2.2.trans sdiff_subset) ha hw)
      (fun h => (different hs hw.1 h).1)
  have he : AEDisjoint storm A H := by
    rw [AEDisjoint,measure_eq_zero_iff_ae_notMem]
    filter_upwards [causal S MeasurableSet.univ] with ω hw he
    exact (different hs hw he.2).2 he.1
  rw [measure_union₀ (show NullMeasurableSet H storm from (pattern_meas t).setOf.nullMeasurableSet) he] at h
  exact lt_of_lt_of_le (ENNReal.lt_add_right (measure_ne_top storm A) (pattern_pos ht).ne') h

end Naive

end RsaFormal.ForceFront.Fluctuation
