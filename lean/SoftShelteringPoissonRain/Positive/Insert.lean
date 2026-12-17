import SoftShelteringPoissonRain.Saturation.Pattern

/-! # One distinguished mark in an unbounded rain -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local Midpoint Window Late Saturation SoftSheltering Filter

abbrev base := intensity univ
abbrev storm := law univ
abbrev RowT (n : ℕ) := Fin n → Atom

def put {n} (x : RowT n) (ω : Sample) := paste (tag ⟨n,x⟩) ω

theorem put_meas (n) : Measurable (fun z : RowT n × Sample => put z.1 z.2) :=
  paste_meas.comp (((tag_meas.comp (measurable_layer _)).comp measurable_fst).prodMk measurable_snd)

theorem raw_put {n} (x : RowT n) (ω : Sample) :
    raw (put x ω) = range x ∪ raw ω := by rw [put,raw_paste,raw_tag]; rfl

def addMark (p : Atom) := put (fun _ : Fin 1 => p)

theorem mark_meas : Measurable (fun z : Atom × Sample => addMark z.1 z.2) :=
  (put_meas 1).comp (f := fun z : Atom × Sample => (fun _ : Fin 1 => z.1,z.2)) ((Measurable.of_eval fun _ => measurable_fst).prodMk measurable_snd)

theorem raw_mark (p : Atom) (ω : Sample) :
    raw (addMark p ω) = insert p (raw ω) := by
  rw [addMark,raw_put]
  ext; simp

variable {G : Sky → Prop} {P : Atom → Sky → Prop}

theorem mark_test (h : Measurable (fun z : Atom × Sample => P z.1 (raw z.2))) :
    Measurable (fun z : Atom × Sample => P z.1 (insert z.1 (raw z.2))) := by
  simpa only [Function.comp_def,raw_mark] using
    h.comp (f := fun z : Atom × Sample => (z.1,addMark z.1 z.2)) (measurable_fst.prodMk mark_meas)

private theorem put_back {n} (x : RowT (n+1)) (i : Fin (n+1)) :
    insert (x i) (pts (rest x i)) = range x := by
  ext q
  constructor
  · rintro (rfl|⟨j,rfl⟩)
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
  · rintro ⟨j,rfl⟩
    by_cases hj : j = i
    · exact .inl (congrArg x hj)
    · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
      exact .inr ⟨_,rfl⟩

theorem one_finite (μ : Measure Atom) [IsFiniteMeasure μ] (hμ : μ ≤ ambient)
    (hm : Measurable (fun z : Atom × Sample => P z.1 (raw z.2)))
    (hu : ∀ᵐ a ∂process μ, ∀ p ∈ pts a, ∀ q ∈ pts a, P p (pts a) → P q (pts a) → p = q) :
    process μ {a | ∃ p ∈ pts a, P p (pts a)} =
      ∫⁻ q, process μ {a | P q (insert q (pts a))} ∂μ := by
  let B := {z : Atom × Rain | P z.1 (insert z.1 (pts z.2))}
  have hb : MeasurableSet B := by
    simpa only [preimage_ofPred_eq,Prod.map_fst,Prod.map_snd,id_eq,raw_tag] using (mark_test hm).setOf.preimage
      (measurable_id.prodMap tag_meas)
  let f := B.indicator (1 : Atom × Rain → ℝ≥0∞)
  have hf : Measurable f := measurable_one.indicator hb
  have he (q : Atom) : process μ {a | P q (insert q (pts a))} = ∫⁻ a, f (q,a) ∂process μ := by
    have eq : (fun a => f (q,a)) = (Prod.mk q ⁻¹' B).indicator 1 := by ext; simp [f,indicator]
    rw [eq,lintegral_indicator_one (hb.preimage measurable_prodMk_left)]
    rfl
  have hi : ∀ᵐ a ∂process μ, Function.Injective (Prod.snd ∘ a.2) := by
    rw [process_eq]
    exact Measure.ae_smul_measure (tables_distinct _ measurable_snd fun t =>
      le_bot_iff.mp ((hμ _).trans_eq (atomless_time t))) _
  have ha := on_row (Q := fun X => ∃ p ∈ X, P p X)
    (search measurable_id (P := fun ω p => P p (raw ω)) (hm.comp measurable_swap)).setOf
  simp_rw [he]
  rw [← process_mecke μ hf,← lintegral_indicator_one ha]
  apply lintegral_congr_ae
  filter_upwards [hi,hu] with a hi hu
  obtain ⟨n,x⟩ := a
  cases n with
  | zero => simp [pts,indicator,deletionSum]
  | succ n =>
    have hf' (i) : f (x i,rest x i) = if P (x i) (range x) then 1 else 0 := by
      simp [f,B,indicator,put_back]
    rw [deletionSum]
    by_cases hc : ∃ p ∈ range x, P p (range x)
    · rw [indicator_of_mem (show (⟨_,x⟩ : Rain) ∈ {a | ∃ p ∈ pts a, P p (pts a)} from hc)]
      obtain ⟨_,⟨i,rfl⟩,hp⟩ := hc
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · exact (hf' i).symm ▸ (ite_eq_left hp).symm
      · intro j _ hn
        rw [show (⟨n,fun k => x (j.succAbove k)⟩ : Rain) = rest x j from rfl,hf']
        exact ite_eq_right fun hj => hn (hi (congrArg Prod.snd (hu _ ⟨j,rfl⟩ _ ⟨i,rfl⟩ hj hp)))
    · rw [indicator_of_notMem (show (⟨_,x⟩ : Rain) ∉ {a | ∃ p ∈ pts a, P p (pts a)} from hc)]
      exact (Finset.sum_eq_zero fun i _ => (hf' i).trans (ite_eq_right fun hp => hc ⟨_,⟨i,rfl⟩,hp⟩)).symm

end RsaFormal.ForceFront.Positive
