import SoftShelteringPoissonRain.Front.Tables

/-! # From the chronological greedy history to the law of its accepted table

Indices are labels, not arrival ranks. The decision at a label reads only
strictly earlier accepted labels. There is no independence assertion about
accepted and rejected marks. -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal
open Classical in
attribute [local instance] propDecidable

namespace RsaFormal.ForceFront

abbrev Drop (P : Type*) := P × ℝ
abbrev Record (P : Type*) := Cloud (Drop P)

variable {P : Type*} [MeasurableSpace P]

/-- A symmetric Borel conflict predicate. The planar instance is proved from
the two moving interiors. -/
structure Collision (P : Type*) [MeasurableSpace P] where
  hit : P → P → Prop
  symm : ∀ {p q}, hit p q → hit q p
  meas : MeasurableSet {z : P × P | hit z.1 z.2}

variable (C : Collision P) (D : Set (Drop P)) {n : ℕ}

/-- D is the open part of the proposal window. -/
def Greedy (x : Fin n → Drop P) (s : Finset (Fin n)) : Prop :=
  ∀ i, i ∈ s ↔ x i ∈ D ∧ ∀ j ∈ s, (x j).2 < (x i).2 → ¬ C.hit (x i).1 (x j).1

theorem greedy_unique (x : Fin n → Drop P) : ∃! s, Greedy C D x s := by
  let H : Set (Drop P × Drop P) := {z | z.2 ∈ D ∧ C.hit z.1.1 z.2.1}
  obtain ⟨b,hb,_⟩ := validHistory_unique Prod.snd H x
  let s := Finset.univ.filter fun i => x i ∈ D ∧ b i
  have hs : Greedy C D x s := by
    intro i
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun _ => (hb i).trans ?_
    exact ⟨fun h j hj lt hit => h j lt ⟨hj.1,hit⟩ hj.2,
      fun h j lt hh hj => h j ⟨hh.1,hj⟩ lt hh.2⟩
  refine ⟨s,hs,fun t ht => ?_⟩
  ext i
  induction i using (finite_time_order Prod.snd x).induction with
  | h i ih =>
    rw [ht i,hs i]
    exact and_congr_right fun _ => ⟨fun h j hj lt => h j ((ih j lt).mpr hj) lt,
      fun h j hj lt => h j ((ih j lt).mp hj) lt⟩

/-- Starting from the empty field, examine the proposal times in increasing
order. Inactive proposals make no decision. -/
def winners (x : Fin n → Drop P) := (greedy_unique C D x).choose

theorem wins (x : Fin n → Drop P) : Greedy C D x (winners C D x) :=
  (greedy_unique C D x).choose_spec.1

def accepted (a : Record P) : Record P := subrow (winners C D a.2) a.2

theorem winner_set_meas (hD : MeasurableSet D) {k : ℕ} (s : Finset (Fin k)) :
    MeasurableSet {x : Fin k → Drop P | winners C D x = s} := by
  have he (x : Fin k → Drop P) : winners C D x = s ↔ Greedy C D x s :=
    ⟨fun e => e ▸ wins C D x, fun h => ((greedy_unique C D x).choose_spec.2 _ h).symm⟩
  simp only [he, Greedy]
  apply Measurable.setOf
  refine Measurable.forall fun i => Measurable.iff measurable_const
    ((hD.mem.comp (measurable_pi_apply i)).and (Measurable.forall fun j =>
      Measurable.imp measurable_const (Measurable.imp ?_ ?_)))
  · exact (measurableSet_lt (measurable_pi_apply (X := fun _ => Drop P) j).snd
      (measurable_pi_apply (X := fun _ => Drop P) i).snd).mem
  · exact C.meas.compl.mem.comp ((measurable_pi_apply i).fst.prodMk (measurable_pi_apply j).fst)

theorem winner_meas (hD : MeasurableSet D) (i : Fin n) :
    MeasurableSet {x : Fin n → Drop P | i ∈ winners C D x} := by
  have he : {x : Fin n → Drop P | i ∈ winners C D x} =
      ⋃ s : Finset (Fin n), ⋃ (_ : i ∈ s), {x | winners C D x = s} := by
    ext x
    simp
  rw [he]
  exact MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => winner_set_meas _ _ hD s

theorem measurable_accepted (hD : MeasurableSet D) : Measurable (accepted C D) := by
  apply measurable_on_layers
  intro k S hS
  have he : (fun x => accepted C D ⟨k,x⟩) ⁻¹' S =
      ⋃ s, {x | winners C D x = s} ∩ subrow s ⁻¹' S := by
    ext x
    simp [accepted]
  rw [he]
  exact MeasurableSet.iUnion fun s => (winner_set_meas _ _ hD s).inter (measurable_subrow s hS)

def compatible (a : Record P) : Prop :=
  ∀ i j, i ≠ j → ¬ C.hit (a.2 i).1 (a.2 j).1

def inside (a : Record P) : Prop := ∀ i, a.2 i ∈ D

/-- Positions of extra proposals which would change this accepted table.
Equality belongs to the hole because only a *strictly* earlier drop blocks. -/
def hole (a : Record P) : Set (Drop P) :=
  {q | q ∈ D ∧ ∀ i, C.hit q.1 (a.2 i).1 → q.2 ≤ (a.2 i).2}

theorem compatible_meas : MeasurableSet {a | compatible C a} := by
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro k
  change MeasurableSet {x : Fin k → Drop P | ∀ i j, i ≠ j → ¬ C.hit (x i).1 (x j).1}
  exact (Measurable.forall fun i => Measurable.forall fun j => Measurable.imp measurable_const
    (C.meas.compl.mem.comp ((measurable_pi_apply i).fst.prodMk (measurable_pi_apply j).fst))).setOf

theorem inside_meas (hD : MeasurableSet D) : MeasurableSet {a | inside D a} := by
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro k
  change MeasurableSet {x : Fin k → Drop P | ∀ i, x i ∈ D}
  exact (Measurable.forall fun i => hD.mem.comp (measurable_pi_apply i)).setOf

theorem hole_meas (hD : MeasurableSet D) :
    MeasurableSet {z : Drop P × Record P | z.1 ∈ hole C D z.2} := by
  apply measurable_cloud_sections
  intro k
  change MeasurableSet {z : Drop P × (Fin k → Drop P) | z.1 ∈ D ∧
    ∀ i, C.hit z.1.1 (z.2 i).1 → z.1.2 ≤ (z.2 i).2}
  exact ((hD.mem.comp measurable_fst).and (Measurable.forall fun i =>
    (C.meas.mem.comp (measurable_fst.fst.prodMk
      ((measurable_pi_apply i).comp measurable_snd).fst)).imp (measurableSet_le
      measurable_fst.snd ((measurable_pi_apply i).comp measurable_snd).snd).mem)).setOf

theorem void_joint {Z : Type*} [MeasurableSpace Z] {U : Z → Set (Drop P)}
    (h : MeasurableSet {z : Drop P × Z | z.1 ∈ U z.2}) :
    MeasurableSet {z : Z × Record P | z.2 ∈ voidEvent (U z.1)} := by
  apply measurable_cloud_sections
  intro k
  change MeasurableSet {z : Z × (Fin k → Drop P) | ∀ i, z.2 i ∉ U z.1}
  exact (Measurable.forall fun i =>
    h.compl.mem.comp (((measurable_pi_apply i).comp measurable_snd).prodMk measurable_fst)).setOf

theorem row_compatible (C : Collision P) (v : Fin n → Drop P) (s : Finset (Fin n)) :
    compatible C (subrow s v) ↔
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ C.hit (v i).1 (v j).1 := by
  constructor
  · intro h i hi j hj ne
    obtain ⟨i,rfl⟩ := row_surj hi
    obtain ⟨j,rfl⟩ := row_surj hj
    exact h i j (fun e => ne (congrArg _ e))
  · exact fun h i j ne => h _ (row_mem s i) _ (row_mem s j)
      (fun e => ne ((s.orderEmbOfFin rfl).injective e))

/-- Deterministic certificate for exactly one two-colouring. The reverse
direction checks every omitted label against an earlier *selected* label. -/
theorem split_greedy {x : Fin n → Drop P} (ht : Function.Injective (Prod.snd ∘ x))
    (s : Finset (Fin n)) :
    (compatible C (subrow s x) ∧ inside D (subrow s x) ∧
      subrow sᶜ x ∈ voidEvent (hole C D (subrow s x))) ↔ s = winners C D x := by
  have hv : subrow sᶜ x ∈ voidEvent (hole C D (subrow s x)) ↔
      ∀ j ∉ s, ¬(x j ∈ D ∧ ∀ i ∈ s, C.hit (x j).1 (x i).1 → (x j).2 ≤ (x i).2) := by
    change (∀ i, (subrow sᶜ x).2 i ∉ hole C D (subrow s x)) ↔ _
    rw [subrow_all sᶜ x (· ∉ hole C D (subrow s x))]
    simp only [Finset.mem_compl, hole, mem_ofPred_eq]
    exact forall_congr' fun j => forall_congr' fun _ => not_congr
      (and_congr_right fun _ => subrow_all s x (fun p => C.hit (x j).1 p.1 → (x j).2 ≤ p.2))
  have hd : inside D (subrow s x) ↔ ∀ i ∈ s, x i ∈ D := subrow_all s x (· ∈ D)
  rw [row_compatible,hd,hv]
  constructor
  · rintro ⟨hpair,hopen,homit⟩
    apply (greedy_unique C D x).choose_spec.2
    intro i
    refine ⟨fun hi => ⟨hopen i hi, fun j hj lt => hpair i hi j hj
      (fun e => (ne_of_lt lt) (congrArg (fun k => (x k).2) e.symm))⟩, fun h => ?_⟩
    by_contra hn
    exact homit i hn ⟨h.1,fun j hj hit => le_of_not_gt fun lt => h.2 j hj lt hit⟩
  · rintro rfl
    have h := wins C D x
    refine ⟨?_,fun i hi => ((h i).mp hi).1,?_⟩
    · intro i hi j hj ne hit
      rcases lt_or_gt_of_ne (mt (@ht i j) ne) with lt|lt
      · exact ((h j).mp hj).2 i hi lt (C.symm hit)
      · exact ((h i).mp hi).2 j hj lt hit
    · rintro j hn ⟨hd',hu⟩
      exact hn ((h j).mpr ⟨hd',fun i hi lt hit => (hu i hi hit).not_gt lt⟩)

/-- The unordered accepted-table density is a conclusion of the greedy
history theorem. No conditioning on a specified zero-probability table. -/
theorem density [Inhabited P] (μ : Measure (Drop P)) [IsFiniteMeasure μ]
    (hD : MeasurableSet D) (ht : ∀ u, μ (Prod.snd ⁻¹' {u}) = 0)
    {F : Record P → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ a, F (accepted C D a) ∂process μ) =
      ∫⁻ a, if compatible C a ∧ inside D a then
        F a * ENNReal.ofReal (Real.exp (-μ.real (hole C D a))) else 0 ∂tables μ := by
  let f (z : Record P × Record P) :=
    if compatible C z.1 ∧ inside D z.1 ∧ z.2 ∈ voidEvent (hole C D z.1) then F z.1 else 0
  have hf : Measurable f := Measurable.ite
    (((compatible_meas C).preimage measurable_fst).inter
      (((inside_meas D hD).preimage measurable_fst).inter (void_joint (hole_meas C D hD))))
    (hF.comp measurable_fst) measurable_const
  have e : (fun a => F (accepted C D a)) =ᵐ[tables μ] fun a =>
      ∑ s : Finset (Fin a.1), f (subrow s a.2,subrow sᶜ a.2) := by
    filter_upwards [tables_distinct μ measurable_snd ht] with a ha
    simp [f, split_greedy C D ha, accepted]
  rw [process_eq, lintegral_smul_measure, smul_eq_mul, lintegral_congr_ae e, tables_split μ hf,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro a
  by_cases h : compatible C a ∧ inside D a
  · have hm : MeasurableSet (hole C D a) :=
      (hole_meas C D hD).preimage (measurable_prodMk_right (y := a))
    have he : (fun b => f (a,b)) = (voidEvent (hole C D a)).indicator (fun _ => F a) := by
      funext b
      simp [f,h.1,h.2, Set.indicator]
    rw [he, lintegral_indicator (void_meas hm), setLIntegral_const, tables_void μ hm,
      ite_eq_left h, mul_left_comm, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
    ring_nf
  · have he (b) : f (a,b) = 0 := ite_eq_right fun H => h ⟨H.1,H.2.1⟩
    simp only [he, h, ↓reduceIte, lintegral_zero, mul_zero]

end RsaFormal.ForceFront
