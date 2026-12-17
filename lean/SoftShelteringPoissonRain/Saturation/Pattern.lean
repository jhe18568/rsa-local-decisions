import SoftShelteringPoissonRain.Saturation.Remainder

/-! # A null family of finite rain tables cannot occur as any subtable -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

variable {n : ℕ} {Q : Sky → Prop}

/-- This includes all finite selections, even when the selection rule
itself depends on the rest of the infinite input. -/
def contains (Q : Sky → Prop) (X : Sky) := ∃ Y ⊆ X, Y.Finite ∧ Q Y

theorem select_n (n : ℕ) {E : Type*} [MeasurableSpace E] {f : E → Sample}
    (hf : Measurable f) {A : E → (Fin n → Atom) → Prop}
    (ha : Measurable (fun z : E × (Fin n → Atom) => A z.1 z.2)) :
    Measurable (fun z => ∃ x : Fin n → Atom, range x ⊆ raw (f z) ∧ A z x) := by
  induction n generalizing E with
  | zero =>
    have he (z) : (∃ x : Fin 0 → Atom, range x ⊆ raw (f z) ∧ A z x) ↔ A z Fin.elim0 := by
      refine ⟨fun ⟨x,_,h⟩ => ?_, fun h => ⟨_,by simp,h⟩⟩
      rwa [Subsingleton.elim (Fin.elim0 : Fin 0 → Atom) x]
    simp_rw [he]
    exact ha.comp (f := fun z => (z,Fin.elim0)) (measurable_id.prodMk measurable_const)
  | succ n ih =>
    have he (z) : (∃ x : Fin (n+1) → Atom, range x ⊆ raw (f z) ∧ A z x) ↔
        ∃ q ∈ raw (f z), ∃ y : Fin n → Atom, range y ⊆ raw (f z) ∧
          A z (Fin.cons q y) := by
      constructor
      · rintro ⟨x,hx,h⟩
        refine ⟨x 0,hx ⟨0,rfl⟩,Fin.tail x,?_,by rwa [Fin.cons_self_tail]⟩
        exact range_subset_iff.mpr fun i => hx ⟨i.succ,rfl⟩
      · rintro ⟨q,hq,y,hy,h⟩
        refine ⟨_,range_subset_iff.mpr ?_,h⟩
        intro i
        cases i using Fin.cases with
        | zero => simpa
        | succ i => simpa using hy (show y i ∈ range y from ⟨i,rfl⟩)
    have hm : Measurable (fun z : (E × Atom) × (Fin n → Atom) =>
        (Fin.cons z.1.2 z.2 : Fin (n+1) → Atom)) := by
      apply Measurable.of_eval
      intro i
      cases i using Fin.cases with
      | zero => simp only [Fin.cons_zero]; exact measurable_fst.snd
      | succ i => simp only [Fin.cons_succ]; exact (measurable_pi_apply i).comp measurable_snd
    simp_rw [he]
    exact search hf (P := fun z q => ∃ y : Fin n → Atom, range y ⊆ raw (f z) ∧ A z (Fin.cons q y))
      (ih (hf.comp measurable_fst) (A := fun z y => A z.1 (Fin.cons z.2 y))
        (ha.comp (measurable_fst.fst.prodMk hm)))

theorem on_row (hq : MeasurableSet {ω | Q (raw ω)}) :
    MeasurableSet {a | Q (pts a)} := by
  simpa only [preimage_ofPred_eq,raw_tag] using hq.preimage tag_meas

theorem contains_meas (hq : MeasurableSet {ω | Q (raw ω)}) :
    MeasurableSet {ω | contains Q (raw ω)} := by
  have he (X) : contains Q X ↔ ∃ n, ∃ v : Fin n → Atom, range v ⊆ X ∧ Q (range v) := by
    constructor
    · rintro ⟨Y,hy,hf,h⟩
      let e := hf.toFinset.equivFin.symm
      let v := fun j => (e j).val
      have hv : range v = Y := by
        ext q
        exact ⟨by rintro ⟨j,rfl⟩; exact hf.mem_toFinset.mp (e j).property,
          fun hq => ⟨e.symm ⟨q,hf.mem_toFinset.mpr hq⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩⟩
      exact ⟨_,v,by rw [hv]; exact ⟨hy,h⟩⟩
    · rintro ⟨n,v,hv,h⟩
      exact ⟨_,hv,finite_range v,h⟩
  simp only [he]
  exact (Measurable.exists fun n =>
    select_n n measurable_id (A := fun _ v => Q (range v))
      ((on_row hq).mem.comp ((measurable_layer n).comp measurable_snd))).setOf

variable (μ : Measure Atom) [IsFiniteMeasure μ]

theorem subset_null (hq : MeasurableSet {ω | Q (raw ω)})
    (hz : tables μ {a | Q (pts a)} = 0) :
    ∀ᵐ a ∂process μ, ¬ contains Q (pts a) := by
  let f := fun z : Rain × Rain => {a | Q (pts a)}.indicator (1 : Rain → ℝ≥0∞) z.1
  have hf : Measurable f := (measurable_one.indicator (on_row hq)).comp measurable_fst
  have h := tables_split μ hf
  have hr : (∫⁻ a, ∫⁻ b, f (a,b) ∂tables μ ∂tables μ) = 0 := by
    refine (lintegral_congr_ae (g := fun _ => (0 : ℝ≥0∞)) ?_).trans (by simp)
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with a ha
    simp [f,indicator,ha]
  rw [hr] at h
  rw [process_eq]
  apply Measure.ae_smul_measure
  rw [ae_iff]
  simp only [not_not]
  rw [← lintegral_indicator_one (on_row (contains_meas hq))]
  refine le_bot_iff.mp ((lintegral_mono ?_).trans_eq h)
  intro a
  by_cases he : a ∈ {x | contains Q (pts x)}
  · rw [indicator_of_mem he,Pi.one_apply]
    obtain ⟨Y,hy,_,hY⟩ := he
    let s := slots Y a
    have hx : pts (subrow s a.2) = Y := (pts_keep Y a).trans (inter_eq_self_of_subset_right hy)
    apply le_trans _ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ s))
    exact (indicator_of_mem (show subrow s a.2 ∈ {a | Q (pts a)} from (show Q (pts (subrow s a.2)) from hx.symm ▸ hY))
      (1 : Rain → ℝ≥0∞)).symm.le
  · rw [indicator_of_notMem he]
    exact bot_le

end RsaFormal.ForceFront.Saturation
