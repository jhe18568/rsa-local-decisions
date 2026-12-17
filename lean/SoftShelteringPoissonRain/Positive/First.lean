import SoftShelteringPoissonRain.Positive.Targets

/-! # The first hit contributes a single mark, even for a nonexclusive target -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

variable {S : Scene} {Ω C : Set Pose} {z : Point} {r d : ℝ} {t : ℝ≥0∞}

def singletonRow (p : Atom) : RowT 1 := fun _ => p

def afterFirst (S : Scene) (Ω C : Set Pose) (t : ℝ≥0∞) (z : Point) (r d : ℝ) (p : Atom) :=
  (hit Ω C t z r d).next S (singletonRow p)

def limitTimes (t : ℝ≥0∞) := {s : ℝ | 0 < s ∧ ENNReal.ofReal s < t}

theorem times_meas (t) : MeasurableSet (limitTimes t) :=
  measurableSet_Ioi.inter (measurableSet_lt measurable_id.ennreal_ofReal measurable_const)

theorem times_finite {u : ℝ} (hu : 0 < u) : limitTimes (ENNReal.ofReal u) = Ioo 0 u := by
  ext s
  exact and_congr_right fun _ => ENNReal.ofReal_lt_ofReal_iff hu

@[simp] theorem times_top : limitTimes ⊤ = Ioi 0 := by
  ext s
  exact and_iff_left ENNReal.ofReal_lt_top

theorem first_layer (S : Scene) (Ω C t z r d p) :
    (hit Ω C t z r d).layer S (singletonRow p) = C ∪ (Ω ∩ ban S p.1) := by
  ext q
  simp [hit,Task.layer,singletonRow,ban]

/-- Every part of the first-hit test has the same deadline. In
particular this also holds for compatible poses in the target. -/
theorem first_test (S : Scene) (Ω C t z r d p) :
    (afterFirst S Ω C t z r d p).A = space (C ∪ (Ω ∩ ban S p.1)) ∩ earlier p.2 := by
  ext q
  change ((q.1 ∈ _ ∧ q.2 < p.2 ∧ ¬ stops S (range (singletonRow p)) q) ↔ _)
  rw [first_layer]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,by
    rintro ⟨_,⟨_,rfl⟩,he,_⟩
    exact he.not_gt h.2⟩⟩

theorem first_free (S : Scene) (Ω C t z r d p) :
    (afterFirst S Ω C t z r d p).D = Ω \ (C ∪ (Ω ∩ ban S p.1)) := by
  unfold afterFirst Task.next
  rw [first_layer]
  rfl

theorem single_legal (S : Scene) (Ω C t z r d p) :
    (hit Ω C t z r d).legal S (singletonRow p) ↔ p.1 ∈ C := by
  exact ⟨fun h => h.1 0,fun h => ⟨fun _ => h,
    fun {_ _} e => (e.ne (by omega)).elim,
    fun _ _ he => (he (by omega)).elim⟩⟩

theorem hit_weight (S : Scene) (Ω C t z r d Y) :
    (hit Ω C t z r d).weight S Y = if ∃ p ∈ Y, p.1 ∈ C ∧ p ∈ active t
      then 1 else 0 := by
  simp [Task.weight,Task.price,Task.asks,Task.forbidden,hit,space]

theorem hit_head (S : Scene) (Ω C t z r d p) :
    (hit Ω C t z r d).delta S (singletonRow p) =
      if p.1 ∈ C ∧ p ∈ active t then 1 else 0 := by
  have he : Task.beforeLast (singletonRow p) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨⟨_,rfl⟩,h⟩
    exact (lt_irrefl p.2) h
  rw [Task.delta,he,hit_weight,hit_weight]
  simp [singletonRow]

theorem hit_short (S : Scene) (Ω C t z r d) {k : ℕ} (hk : 0 < k) (x : RowT (k+1))
    (hl : (hit Ω C t z r d).legal S x) : (hit Ω C t z r d).delta S x = 0 := by
  have ht : (x 0).2 < Task.cutoff x := hl.2.1 (show (0 : Fin (k+1)) < Fin.last k from
    by exact Fin.mk_lt_mk.mpr hk)
  have he : (∃ p ∈ range x, p.1 ∈ C ∧ p ∈ active t) ↔
      ∃ p ∈ Task.beforeLast x, p.1 ∈ C ∧ p ∈ active t := by
    constructor
    · rintro ⟨_,⟨i,rfl⟩,_,h⟩
      exact ⟨_,⟨⟨0,rfl⟩,ht⟩,hl.1 0,active_down h (hl.2.1.monotone (Fin.zero_le i))⟩
    · exact fun ⟨p,hp,h⟩ => ⟨p,hp.1,h⟩
  rw [Task.delta,hit_weight,hit_weight,he,tsub_self]

theorem hit_skip (S : Scene) (Ω C t z r d) {k} (hk : 0 < k) (P : Task → ℝ≥0∞) :
    (hit Ω C t z r d).step S P k = 0 := by
  unfold Task.step
  refine (lintegral_congr (g := fun _ => 0) fun x => ?_).trans lintegral_zero
  split
  · rename_i hl
    rw [hit_short _ _ _ _ _ _ _ hk x hl,zero_mul]
  · rfl

theorem first_family (S : Scene) (ho : MeasurableSet Ω) (hc : MeasurableSet C) (t z r d) :
    Task.Family (afterFirst S Ω C t z r d) :=
  (hit_borel ho hc _ _ _ _).const.next S (x := singletonRow) (Measurable.of_eval fun _ => measurable_id)

theorem first_integral (S : Scene) (_ho : MeasurableSet Ω) (hc : MeasurableSet C) (t z r d)
    {P : Task → ℝ≥0∞} (hm : Measurable (fun p => P (afterFirst S Ω C t z r d p))) :
    (hit Ω C t z r d).step S P 0 = ∫⁻ x in C, ∫⁻ s in limitTimes t,
      P (afterFirst S Ω C t z r d (x,s)) ∂volume ∂poseMeasure := by
  let e := MeasurableEquiv.funUnique (Fin 1) Atom
  have he := (measurePreserving_funUnique base (Fin 1)).symm e
  unfold Task.step
  refine Eq.trans (he.lintegral_comp_emb e.symm.measurableEmbedding (fun x : RowT 1 =>
    if (hit Ω C t z r d).legal S x then (hit Ω C t z r d).delta S x *
      P ((hit Ω C t z r d).next S x) else 0)).symm ?_
  have eq : base.restrict (space C ∩ active t) =
      (poseMeasure.restrict C).prod (volume.restrict (limitTimes t)) := by
    have hd : MeasurableSet (space C ∩ active t) :=
      (hc.preimage measurable_fst).inter (active_meas t)
    rw [base,intensity,Measure.restrict_restrict hd,Measure.prod_restrict,ambient]
    congr 1
    ext p
    simp [space,active,limitTimes,and_assoc,and_left_comm,and_comm]
  rw [← lintegral_prod (fun p : Atom => P (afterFirst S Ω C t z r d p)) hm.aemeasurable,← eq,
    ← lintegral_indicator (s := space C ∩ active t) ((hc.preimage measurable_fst).inter (active_meas t)
      : MeasurableSet (space C ∩ active t))]
  apply lintegral_congr
  intro p
  rw [show e.symm p = singletonRow p from rfl,hit_head]
  simp only [single_legal,indicator,mem_inter_iff,space,mem_preimage,afterFirst]
  by_cases hp : p.1 ∈ C <;> by_cases ht : p ∈ active t <;> simp [hp,ht]

end RsaFormal.ForceFront.Positive
