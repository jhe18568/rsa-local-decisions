import SoftShelteringPoissonRain.Positive.Tuples

/-! # Poisson counts of the actual sets of drops in disjoint spacetime windows -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Projected
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive Real


variable {D : Sky}

theorem count_row {α : Type} (X : Set α) (n : ℕ) :
    X.encard = n ↔ ∃ q : Fin n → α, range q ⊆ X ∧ Function.Injective q ∧ ∀ p ∈ X, p ∈ range q := by
  constructor
  · intro h
    have hf := finite_of_encard_eq_coe h
    let := hf.fintype
    have hc : Fintype.card ↥X = n := by
      rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,ncard_def,h]
      simp
    let e := (Fintype.equivFinOfCardEq hc).symm
    refine ⟨fun i => (e i).val,range_subset_iff.mpr (fun i => (e i).property),
      Subtype.val_injective.comp e.injective,?_⟩
    intro p hp
    exact ⟨e.symm ⟨p,hp⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  · rintro ⟨q,hs,hi,ht⟩
    rw [← Subset.antisymm hs ht,← (finite_range q).cast_ncard_eq,ncard_range_of_injective hi,
      Nat.card_fin]

theorem project_row {α : Type} (f : Atom → α) (X : Sky) (n : ℕ) :
    (f '' X).encard = n ↔ ∃ q : RowT n, range q ⊆ X ∧ Function.Injective (f ∘ q) ∧
      ∀ p ∈ X, f p ∈ range (f ∘ q) := by
  rw [count_row]
  constructor
  · rintro ⟨q,hq,hi,he⟩
    choose u hu hu' using fun i => hq (mem_range_self i)
    have hx : f ∘ u = q := funext hu'
    refine ⟨u,range_subset_iff.mpr hu,?_⟩
    rw [hx]
    exact ⟨hi,fun _ h => he _ (mem_image_of_mem f h)⟩
  · rintro ⟨q,hq,hi,he⟩
    exact ⟨f ∘ q,range_subset_iff.mpr (fun i => mem_image_of_mem _ (hq (mem_range_self i))),
      hi,by rintro _ ⟨p,hp,rfl⟩; exact he p hp⟩

theorem image_count_meas {α : Type} [MeasurableSpace α] [MeasurableEq α] {f : Atom → α}
    (hf : Measurable f) (n : ℕ) :
    Measurable (fun ω => (f '' raw ω).encard = n) := by
  simp_rw [project_row]
  apply exists_row (P := fun q X => Function.Injective (f ∘ q) ∧
    ∀ p ∈ X, f p ∈ range (f ∘ q))
  have hm (i : Fin n) : Measurable (fun a : RowT n × Sample => f (a.1 i)) :=
    hf.comp ((measurable_pi_apply _).comp measurable_fst)
  exact (Measurable.forall fun i => Measurable.forall fun j =>
      (measurableSet_eq_fun (hm i) (hm j)).mem.imp measurable_const).and
    (all_marks measurable_snd (P := fun (a : RowT n × Sample) p => f p ∈ range (f ∘ a.1))
      (Measurable.exists fun i => (measurableSet_eq_fun ((hm i).comp measurable_fst)
        (hf.comp measurable_snd)).mem))

theorem raw_count_meas (n : ℕ) : Measurable (fun ω => (raw ω).encard = n) := by
  simpa only [image_id] using image_count_meas (measurable_id (α := Atom)) n

theorem window_count_meas (hd : MeasurableSet D) (n : ℕ) :
    Measurable (fun ω => (raw ω ∩ D).encard = n) := by
  simpa only [Function.comp_def,raw_cut] using (raw_count_meas n).comp (cut_meas hd)

theorem row_mass (μ : Measure Atom) [IsFiniteMeasure μ] (n : ℕ) :
    process μ {a | a.1 = n} = poissonWeight (rate μ) n := by
  have hm : MeasurableSet {a : Rain | a.1 = n} :=
    measurableSet_eq_fun measurable_cloud_count measurable_const
  rw [process,rain,Measure.sum_apply _ hm,tsum_eq_single n]
  · rw [Measure.smul_apply,Measure.map_apply (measurable_layer _) hm,
      show (Sigma.mk n) ⁻¹' {a : Rain | a.1 = n} = univ by ext; simp,
      measure_univ,smul_eq_mul,mul_one]
  · intro j hj
    rw [Measure.smul_apply,Measure.map_apply (measurable_layer _) hm,
      show (Sigma.mk j) ⁻¹' {a : Rain | a.1 = n} = ∅ by ext; simp [hj],
      measure_empty,smul_zero]

theorem window_count (hd : MeasurableSet D) (hf : base D ≠ ⊤) (n : ℕ) :
    storm {ω | (raw ω ∩ D).encard = n} = poissonWeight (base D).toNNReal n := by
  let μ := base.restrict D
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hf
  have ht (t : ℝ) : μ (Prod.snd ⁻¹' {t}) = 0 :=
    le_bot_iff.mp ((show μ ≤ ambient from Measure.restrict_le_self.trans
      Measure.restrict_le_self) _ |>.trans_eq (atomless_time t))
  have he : ∀ᵐ a ∂process μ, Function.Injective (Prod.snd ∘ a.2) := by
    rw [process_eq]
    exact Measure.ae_smul_measure (tables_distinct _ measurable_snd ht) _
  have hr : rate μ = (base D).toNNReal := by rw [rate]; simp [μ]
  have h := window_law base hd (raw_count_meas n).setOf
  simp only [preimage_ofPred_eq,raw_cut,raw_tag] at h
  rw [← hr,← row_mass μ n]
  refine h.trans (measure_congr ?_)
  filter_upwards [he] with a ha
  change ((range a.2).encard = ↑n) = (a.1 = n)
  rw [← (finite_range a.2).cast_ncard_eq,ncard_range_of_injective ha.of_comp,Nat.card_fin,
    ENat.natCast_inj]

theorem finite_window (hd : MeasurableSet D) (hf : base D ≠ ⊤) :
    ∀ᵐ ω ∂storm, (raw ω ∩ D).Finite := by
  have hm : MeasurableSet {ω | (raw ω).Finite} := by
    have he (X : Sky) : X.Finite ↔ ∃ n : ℕ, X.encard = n :=
      ⟨fun h => h.exists_encard_eq_coe,by rintro ⟨_,h⟩; exact finite_of_encard_eq_coe h⟩
    simp_rw [he]
    exact (Measurable.exists raw_count_meas).setOf
  have : IsFiniteMeasure (base.restrict D) := isFiniteMeasure_restrict.mpr hf
  have hh := window_ae base hd hm (Eventually.of_forall fun a => by
    rw [mem_ofPred_eq,raw_tag]; exact finite_range _)
  simpa only [mem_ofPred_eq,raw_cut] using hh

end RsaFormal.ForceFront.Projected
