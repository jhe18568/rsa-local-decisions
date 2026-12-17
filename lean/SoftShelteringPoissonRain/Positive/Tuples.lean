import SoftShelteringPoissonRain.Positive.Palm

/-! # One chronological tuple, with the full factorial measure and no symmetry divisor -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

variable {G : Sky → Prop} {n : ℕ}

theorem rows_integral {E : Type} [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ]
    {f : (Fin (n+1) → E) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂iidArray μ (n+1)) =
      ∫⁻ p, ∫⁻ y, f (Fin.cons p y) ∂iidArray μ n ∂μ := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0)
  have hm : Measurable (fun z : E × (Fin n → E) => f (Fin.cons z.1 z.2)) := by
    apply hf.comp
    apply Measurable.of_eval
    intro i
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact measurable_fst
    | succ i => simp only [Fin.cons_succ]; exact (measurable_pi_apply _).comp measurable_snd
  rw [← lintegral_prod _ hm.aemeasurable,← h.lintegral_comp hm]
  apply lintegral_congr
  intro x
  change f x = f (Fin.cons (x 0) (fun j => x ((0 : Fin (n+1)).succAbove j)))
  simp only [Fin.succAbove_zero]
  rw [show (fun j => x j.succ) = Fin.tail x from rfl,Fin.cons_self_tail]

theorem exists_row {P : RowT n → Sky → Prop}
    (hp : Measurable (fun z : RowT n × Sample => P z.1 (raw z.2))) :
    Measurable (fun ω => ∃ x, range x ⊆ raw ω ∧ P x (raw ω)) :=
  select_n n measurable_id (A := fun ω x => P x (raw ω)) (hp.comp measurable_swap)

theorem put_test {P : RowT n → Sky → Prop}
    (hp : Measurable (fun z : RowT n × Sample => P z.1 (raw z.2))) :
    Measurable (fun z : RowT n × Sample => P z.1 (range z.1 ∪ raw z.2)) := by
  simpa only [Function.comp_def,raw_put] using hp.comp
    (f := fun z : RowT n × Sample => (z.1,put z.1 z.2)) (measurable_fst.prodMk (put_meas n))

theorem cons_meas (n : ℕ) :
    Measurable (fun z : Atom × RowT n => (Fin.cons z.1 z.2 : RowT (n+1))) := by
  apply Measurable.of_eval
  intro i
  cases i using Fin.cases with
  | zero => simp only [Fin.cons_zero]; exact measurable_fst
  | succ i => simp only [Fin.cons_succ]; exact (measurable_pi_apply _).comp measurable_snd

set_option maxHeartbeats 600000 in
/-- The test is evaluated on the full configuration. Uniqueness need
only hold on a measurable event of probability one. -/
theorem tuples {P : RowT n → Sky → Prop}
    (hg : Measurable (fun ω => G (raw ω))) (ha : ∀ᵐ ω ∂storm, G (raw ω))
    (hp : Measurable (fun z : RowT n × Sample => P z.1 (raw z.2)))
    (hi : ∀ x X, P x X → Function.Injective x)
    (hu : ∀ X, G X → ∀ x y, range x ⊆ X → range y ⊆ X → P x X → P y X → x = y) :
    storm {ω | ∃ x, range x ⊆ raw ω ∧ P x (raw ω)} =
      ∫⁻ x, storm {ω | P x (range x ∪ raw ω)} ∂iidArray base n := by
  induction n generalizing G with
  | zero =>
    rw [iidArray,Measure.pi_of_empty _ (Fin.elim0 : RowT 0),lintegral_dirac']
    · refine congrArg storm (Set.ext fun ω => ?_)
      simp only [mem_ofPred_eq,range_eq_empty,empty_union]
      exact ⟨fun ⟨x,_,h⟩ => Subsingleton.elim x Fin.elim0 ▸ h,
        fun h => ⟨_,by simp,h⟩⟩
    · exact measurable_measure_prodMk_left (put_test hp).setOf
  | succ n ih =>
    let A := fun p X => ∃ y : RowT n, range y ⊆ X ∧ P (Fin.cons p y) X
    have hm : Measurable (fun z : Atom × Sample => A z.1 (raw z.2)) :=
      select_n n measurable_snd (A := fun z y => P (Fin.cons z.1 y) (raw z.2))
        (hp.comp (((cons_meas n).comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
          measurable_fst.snd))
    have eu (X : Sky) : (∃ x, range x ⊆ X ∧ P x X) ↔ ∃ p ∈ X, A p X := by
      constructor
      · rintro ⟨x,hx,h⟩
        exact ⟨_,hx ⟨0,rfl⟩,Fin.tail x,range_subset_iff.mpr (fun i => hx ⟨i.succ,rfl⟩),
          by rwa [Fin.cons_self_tail]⟩
      · rintro ⟨p,hp',y,hy,h⟩
        exact ⟨_,by rw [Fin.range_cons]; exact insert_subset hp' hy,h⟩
    have ha' (X : Sky) (h : G X) (p) (h₁ : p ∈ X) (q) (h₂ : q ∈ X) :
        A p X → A q X → p = q := by
      rintro ⟨x,hx,px⟩ ⟨y,hy,py⟩
      exact (Fin.cons_inj.mp (hu _ h _ _ (by rw [Fin.range_cons]; exact insert_subset h₁ hx)
        (by rw [Fin.range_cons]; exact insert_subset h₂ hy) px py)).1
    have hmeas : Measurable (fun x => storm {ω | P x (range x ∪ raw ω)}) :=
      measurable_measure_prodMk_left (put_test hp).setOf
    simp only [eu]
    rw [one hg ha hm ha',rows_integral base hmeas]
    apply lintegral_congr_ae
    filter_upwards [add_ae hg ha] with p hg'
    let B := fun y X => P (Fin.cons p y) (insert p X)
    have hb : Measurable (fun z : RowT n × Sample => B z.1 (raw z.2)) := by
      have h := hp.comp (f := fun z : RowT n × Sample => ((Fin.cons p z.1 : RowT (n+1)),addMark p z.2))
        ((((cons_meas n).comp (f := fun z : RowT n × Sample => (p,z.1)) (measurable_const.prodMk measurable_fst))).prodMk
          (mark_meas.comp (f := fun z : RowT n × Sample => (p,z.2)) (measurable_const.prodMk measurable_snd)))
      simpa only [Function.comp_def,raw_mark] using h
    have hg'' : Measurable (fun ω => G (insert p (raw ω))) := by
      simpa only [Function.comp_def,raw_mark] using
        hg.comp (f := addMark p) (mark_meas.comp (f := Prod.mk p) measurable_prodMk_left)
    have hi' (y : RowT n) X (hy : B y X) : Function.Injective y := by
      intro i j he
      exact Fin.succ_injective _ (hi (Fin.cons p y) (insert p X) hy (a₁ := i.succ) (a₂ := j.succ) (by simpa))
    have hu' X (h : G (insert p X)) x y (hx : range x ⊆ X) (hy : range y ⊆ X)
        (px : B x X) (py : B y X) : x = y :=
      (Fin.cons_inj.mp (hu _ h (Fin.cons p x) (Fin.cons p y) (by rw [Fin.range_cons]; exact insert_subset_insert hx)
        (by rw [Fin.range_cons]; exact insert_subset_insert hy) px py)).2
    simp only [Fin.range_cons,Set.insert_union]
    refine Eq.trans ?_ (ih (G := fun X => G (insert p X)) hg'' hg' hb hi' hu')
    refine congrArg storm (Set.ext fun ω => ?_)
    constructor
    · rintro ⟨y,hy,h⟩
      refine ⟨y,range_subset_iff.mpr fun i => ?_,h⟩
      exact (hy ⟨i,rfl⟩).resolve_left fun he =>
        Fin.succ_ne_zero i (hi (Fin.cons p y) (insert p (raw ω)) h (a₁ := i.succ) (a₂ := 0) (by simpa))
    · rintro ⟨y,hy,h⟩
      exact ⟨y,hy.trans (subset_insert _ _),h⟩

end RsaFormal.ForceFront.Positive
