import SoftShelteringPoissonRain.Positive.Pair

/-! # Mecke integration for a uniquely distinguished mark, including null events -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

variable {G : Sky → Prop} {P : Atom → Sky → Prop}

theorem one_part {D : Sky} (hd : MeasurableSet D) [IsFiniteMeasure (base.restrict D)]
    (hg : Measurable (fun ω => G (raw ω))) (ha : ∀ᵐ ω ∂storm, G (raw ω))
    (hp : Measurable (fun z : Atom × Sample => P z.1 (raw z.2)))
    (hu : ∀ X, G X → ∀ p ∈ X, ∀ q ∈ X, P p X → P q X → p = q) :
    storm {ω | ∃ p ∈ raw ω, p ∈ D ∧ P p (raw ω)} =
      ∫⁻ p in D, storm {ω | P p (insert p (raw ω))} ∂base := by
  let μ := base.restrict D
  have hs : ∀ᵐ a ∂process μ, pts a ⊆ D := by
    filter_upwards [process_inside μ hd (ae_restrict_mem hd)] with a h
    rintro _ ⟨i,rfl⟩
    exact h i
  have ht : ∀ᵐ y ∂restrictRain Dᶜ, raw y ⊆ Dᶜ :=
    supported hd.compl (ae_restrict_mem hd.compl)
  have hm := search measurable_id (P := fun ω p => p ∈ D ∧ P p (raw ω))
    ((hd.mem.comp measurable_snd).and (hp.comp measurable_swap))
  have hj : MeasurableSet {z : (Atom × Sample) × Rain |
      P z.1.1 (insert z.1.1 (pts z.2 ∪ raw z.1.2))} := by
    have h := (mark_test hp).comp
      (f := fun z : (Atom × Sample) × Rain => (z.1.1,paste (tag z.2) z.1.2))
      (measurable_fst.fst.prodMk (paste_meas.comp
        ((tag_meas.comp measurable_snd).prodMk measurable_fst.snd)))
    simpa only [Function.comp_def,raw_paste,raw_tag] using h.setOf
  have he (p) := finite_split (P := fun X => P p (insert p X)) hd
    ((mark_test hp).comp (measurable_prodMk_left (x := p)))
  rw [finite_split (P := fun X => ∃ p ∈ X, p ∈ D ∧ P p X) hd hm]
  simp_rw [he]
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr_ae
    filter_upwards [ht,finite_ae hd hg ha] with y hy hy'
    have hp' : Measurable (fun z : Atom × Sample => P z.1 (raw z.2 ∪ raw y)) := by
      have h := hp.comp (f := fun z : Atom × Sample => (z.1,paste z.2 y))
        (measurable_fst.prodMk (paste_meas.comp (measurable_snd.prodMk measurable_const)))
      simpa only [Function.comp_def,raw_paste] using h
    have hu' : ∀ᵐ a ∂process μ, ∀ p ∈ pts a, ∀ q ∈ pts a,
        P p (pts a ∪ raw y) → P q (pts a ∪ raw y) → p = q := by
      filter_upwards [hy'] with a h
      exact fun p h₁ q h₂ => hu _ h p (.inl h₁) q (.inl h₂)
    simp_rw [← Set.insert_union]
    refine Eq.trans ?_ (one_finite (P := fun p X => P p (X ∪ raw y)) μ
      (Measure.restrict_le_self.trans Measure.restrict_le_self) hp' hu')
    apply measure_congr
    filter_upwards [hs] with a h
    apply propext
    exact ⟨by rintro ⟨p,hp|hp,hD,h'⟩; exact ⟨p,hp,h'⟩; exact (hy hp hD).elim,
      by rintro ⟨p,hp,h'⟩; exact ⟨p,.inl hp,h hp,h'⟩⟩
  · exact (measurable_measure_prodMk_left (ν := process μ) hj).aemeasurable

theorem one (hg : Measurable (fun ω => G (raw ω))) (ha : ∀ᵐ ω ∂storm, G (raw ω))
    (hp : Measurable (fun z : Atom × Sample => P z.1 (raw z.2)))
    (hu : ∀ X, G X → ∀ p ∈ X, ∀ q ∈ X, P p X → P q X → p = q) :
    storm {ω | ∃ p ∈ raw ω, P p (raw ω)} =
      ∫⁻ p, storm {ω | P p (insert p (raw ω))} ∂base := by
  let U (k) := {ω | ∃ p ∈ raw ω, p ∈ shell k ∧ P p (raw ω)}
  have hU (k) : MeasurableSet (U k) :=
    (search measurable_id (P := fun ω p => p ∈ shell k ∧ P p (raw ω))
      (((shell_meas k).mem.comp measurable_snd).and (hp.comp measurable_swap))).setOf
  have hd : Pairwise (Function.onFun (AEDisjoint storm) U) := by
    intro i j hij
    rw [Function.onFun,AEDisjoint,measure_eq_zero_iff_ae_notMem]
    filter_upwards [ha] with ω h
    rintro ⟨⟨p,hp,hi,h₁⟩,⟨q,hq,hj,h₂⟩⟩
    exact shell_sep hij hi (hu _ h p hp q hq h₁ h₂ ▸ hj)
  have he : {ω | ∃ p ∈ raw ω, P p (raw ω)} = ⋃ k, U k := by
    ext ω
    rw [mem_iUnion]
    exact ⟨by rintro ⟨p,hp,h₁⟩; exact ⟨_,p,hp,rfl,h₁⟩,
      by rintro ⟨k,p,hp,_,h₁⟩; exact ⟨p,hp,h₁⟩⟩
  have hw : ⋃ k, shell k = univ := eq_univ_of_forall fun _ => mem_iUnion.mpr ⟨_,rfl⟩
  have hl := lintegral_iUnion (μ := base) shell_meas
    (fun _ _ h => Set.disjoint_left.mpr fun _ hp => shell_sep h hp)
    (fun p => storm {ω | P p (insert p (raw ω))})
  rw [hw,Measure.restrict_univ] at hl
  rw [he,measure_iUnion₀ hd (fun k => (hU k).nullMeasurableSet),hl]
  refine tsum_congr fun k => ?_
  have : IsFiniteMeasure (base.restrict (shell k)) := part_finite base k
  exact one_part (shell_meas k) hg ha hp hu

theorem add_ae (hg : Measurable (fun ω => G (raw ω))) (ha : ∀ᵐ ω ∂storm, G (raw ω)) :
    ∀ᵐ p ∂base, ∀ᵐ ω ∂storm, G (insert p (raw ω)) := by
  have hm : Measurable (fun z : Atom × Sample => ¬ G (raw z.2)) := hg.not.comp measurable_snd
  have he := one (P := fun _ X => ¬ G X) hg ha hm (fun _ h _ _ _ _ h' => (h' h).elim)
  have hz : storm {ω | ∃ _p ∈ raw ω, ¬ G (raw ω)} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    exact ha.mono fun _ h ⟨_,_,h'⟩ => h' h
  have hi := (lintegral_eq_zero_iff (μ := base)
    (measurable_measure_prodMk_left (ν := storm) (mark_test (P := fun _ X => ¬ G X) hm).setOf)).mp (he.symm.trans hz)
  exact hi.mono fun _ h => ae_iff.mpr h

end RsaFormal.ForceFront.Positive
