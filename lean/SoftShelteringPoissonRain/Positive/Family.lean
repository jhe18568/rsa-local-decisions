import SoftShelteringPoissonRain.Positive.Extract

/-! # Measurable families of windows and stopping tests -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Task
variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] {k : ℕ}

structure Family (Q : E → Task) : Prop where
  domain : Measurable (fun z : E × Pose => z.2 ∈ (Q z.1).D)
  localSet : Measurable (fun z : E × Pose => z.2 ∈ (Q z.1).V)
  test : Measurable (fun z : E × Atom => z.2 ∈ (Q z.1).A)
  plain : Measurable (fun e => (Q e).plain)
  marked : Measurable (fun z : E × Atom => z.2 ∈ (Q z.1).mark)
  windows : ∀ i, Measurable (fun z : E × Pose => z.2 ∈ (Q z.1).outer i)

theorem Borel.const {Q : Task} (hb : Q.Borel) : Family (fun _ : E => Q) :=
  ⟨hb.domain.mem.comp measurable_snd,hb.localSet.mem.comp measurable_snd,
    hb.test.mem.comp measurable_snd,measurable_const,hb.marked.mem.comp measurable_snd,
    fun i => (hb.windows i).mem.comp measurable_snd⟩

variable {Q : E → Task} (h : Family Q) (S : Scene)
    {x : E → RowT (k+1)} (hx : Measurable x)

theorem Family.comp (h : Family Q) {f : F → E} (hf : Measurable f) :
    Family (Q ∘ f) :=
  ⟨h.domain.comp (hf.prodMap measurable_id),h.localSet.comp (hf.prodMap measurable_id),
    h.test.comp (hf.prodMap measurable_id),h.plain.comp hf,h.marked.comp (hf.prodMap measurable_id),
    fun i => (h.windows i).comp (hf.prodMap measurable_id)⟩

theorem Family.borel (h : Family Q) (e : E) : (Q e).Borel :=
  ⟨(h.domain.comp (measurable_prodMk_left (x := e))).setOf,
    (h.localSet.comp (measurable_prodMk_left (x := e))).setOf,
    (h.test.comp (measurable_prodMk_left (x := e))).setOf,
    (h.marked.comp (measurable_prodMk_left (x := e))).setOf,
    fun i => ((h.windows i).comp (measurable_prodMk_left (x := e))).setOf⟩

theorem row_stops {n : ℕ} {a : E → RowT n} (ha : Measurable a) {p : E → Atom}
    (hp : Measurable p) : Measurable (fun e => stops S (range (a e)) (p e)) := by
  simp only [stops,exists_range_iff]
  exact Measurable.exists fun i =>
    (measurableSet_le ((measurable_pi_apply i).comp ha).snd hp.snd).mem.and
      (hit_comp S hp.fst ((measurable_pi_apply i).comp ha).fst).mem

theorem cutoff_meas (hx : Measurable x) : Measurable (fun e => cutoff (x e)) :=
  ((measurable_pi_apply _).comp hx).snd

theorem Family.layer (h : Family Q) (hx : Measurable x) :
    Measurable (fun z : E × Pose => z.2 ∈ (Q z.1).layer S (x z.1)) :=
  h.localSet.or (h.domain.and (Measurable.exists fun i =>
    (hit_comp S measurable_snd (((measurable_pi_apply i).comp hx).comp measurable_fst).fst).mem))

theorem Family.next (h : Family Q) (hx : Measurable x) :
    Family (fun e => (Q e).next S (x e)) := by
  have hm := h.layer S hx
  have hd := h.domain.and hm.not
  exact ⟨hd,hd.and (h.windows 0),
    (hm.comp (measurable_fst.prodMk measurable_snd.fst)).and
      ((measurableSet_lt measurable_snd.snd ((cutoff_meas hx).comp measurable_fst)).mem.and
        (row_stops S (hx.comp measurable_fst) measurable_snd).not),
    measurable_const,measurable_const,fun i => h.windows (i+1)⟩

theorem Family.legal (h : Family Q) (hx : Measurable x) :
    Measurable (fun e => (Q e).legal S (x e)) := by
  have hm (i) := (measurable_pi_apply i).comp hx
  have ho : Measurable (fun e => StrictMono (Prod.snd ∘ x e)) := by
    have he (e) : StrictMono (Prod.snd ∘ x e) ↔ ∀ i j, i < j → (x e i).2 < (x e j).2 := by
      exact ⟨fun h _ _ he => h he,fun h _ _ => h _ _⟩
    simp_rw [he]
    exact Measurable.forall fun i => Measurable.forall fun j =>
      measurable_const.imp (measurableSet_lt (hm i).snd (hm j).snd).mem
  exact (Measurable.forall fun i => h.localSet.comp (measurable_id.prodMk (hm i).fst)).and
    (ho.and (Measurable.forall fun i => Measurable.forall fun j =>
      measurable_const.imp (hit_comp S (hm i).fst (hm j).fst).compl.mem))

theorem Borel.next {Q : Task} (hb : Q.Borel) (x : RowT (k+1)) :
    (Q.next S x).Borel := ((hb.const (E := Unit)).next S (x := fun _ => x) measurable_const).borel ()

theorem Family.sufficient (h : Family Q) {n : ℕ} {a : E → RowT n} (ha : Measurable a)
    {f : E → Sample} (hf : Measurable f) {B : E → Sky}
    (hb : Measurable (fun z : E × Atom => z.2 ∈ B z.1)) :
    Measurable (fun e => (Q e).enough S (raw (f e)) (range (a e) ∩ B e)) := by
  have he (e) : (Q e).enough S (raw (f e)) (range (a e) ∩ B e) ↔
      ((Q e).plain ∨ ∃ i, a e i ∈ B e ∧ a e i ∈ (Q e).mark) ∧
      ∀ p ∈ raw (f e), p ∈ (Q e).A →
        ∃ i, a e i ∈ B e ∧ (a e i).2 ≤ p.2 ∧ S.collide p.1 (a e i).1 := by
    simp [enough,asks,stops,and_assoc]
  simp_rw [he]
  have hi (i) := (measurable_pi_apply i).comp ha
  have ht (i) := hb.comp (measurable_id.prodMk (hi i))
  exact (h.plain.or (Measurable.exists fun i =>
    (ht i).and (h.marked.comp (measurable_id.prodMk (hi i))))).and
      (all_marks hf (P := fun e p => p ∈ (Q e).A →
        ∃ i, a e i ∈ B e ∧ (a e i).2 ≤ p.2 ∧ S.collide p.1 (a e i).1)
        (h.test.imp (Measurable.exists fun i => ((ht i).comp measurable_fst).and
          ((measurableSet_le ((hi i).snd.comp measurable_fst) measurable_snd.snd).mem.and
            (hit_comp S measurable_snd.fst ((hi i).fst.comp measurable_fst)).mem))))

theorem Family.row (h : Family Q) {n : ℕ} {a : E → RowT n} (ha : Measurable a)
    {f : E → Sample} (hf : Measurable f) :
    Measurable (fun e => (Q e).enough S (raw (f e)) (range (a e))) := by
  simpa only [inter_univ] using h.sufficient S ha hf (B := fun _ => univ) measurable_const

theorem Family.gain (h : Family Q) (hx : Measurable x) {f : E → Sample} (hf : Measurable f) :
    Measurable (fun e => (Q e).gain S (x e) (raw (f e))) :=
  (h.row S hx hf).and (h.sufficient S hx hf (B := fun e => earlier (cutoff (x e)))
    (measurableSet_lt measurable_snd.snd ((cutoff_meas hx).comp measurable_fst)).mem).not

theorem Family.empty (h : Family Q) {f : E → Sample} (hf : Measurable f) :
    Measurable (fun e => (Q e).enough S (raw (f e)) ∅) := by
  simpa only [range_eq_empty] using h.row S (a := fun _ => (Fin.elim0 : RowT 0)) measurable_const hf

end Task

end RsaFormal.ForceFront.Positive
