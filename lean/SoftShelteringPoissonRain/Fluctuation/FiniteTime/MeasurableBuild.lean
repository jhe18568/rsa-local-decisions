import SoftShelteringPoissonRain.Fluctuation.FiniteTime.Measurable

/-! # Measurability of the actual compiled matrices, including inactive rows -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Clock
open Clocks

variable {E : Type} [MeasurableSpace E] {m k n : ℕ}
  {Q : E → Vec m → Task} {a : E → vector n} {F : E → Form m}

theorem stamp_meas (ha : Measurable a) (r : Fin n → Fin m) :
    Measurable (fun e => stamped (a e) r 1) :=
  Measurable.of_eval fun i => ((measurable_pi_apply i).comp ha).prodMk measurable_const

theorem zone_joint (hq : Task.Family (fun e => Q e 1)) (S : Scene)
    (ha : Measurable a) (r : Fin n → Fin m) (I) :
    Region (fun e => zone (Q e) S (a e) r I) := by
  have he (e) (p) : stops S (group (a e) r I 1) p ↔
      ∃ i ∈ I, Clocks.clock 1 (r i) ≤ p.2 ∧ S.collide p.1 (a e i) := by
    simp [group,stamped,stops]
  unfold Region zone Task.forbidden
  simp only [mem_ofPred_eq,he]
  exact hq.test.and (Measurable.exists fun i => measurable_const.and
    ((measurableSet_le measurable_const measurable_snd.snd).mem.and
      (hit_comp S measurable_snd.fst (((measurable_pi_apply i).comp ha).comp
        measurable_fst)).mem)).not

theorem valid_joint (hq : Task.Family (fun e => Q e 1)) (S : Scene)
    (ha : Measurable a) (r : Fin n → Fin m) (I) :
    Measurable fun e => valid (Q e) S (a e) r I := by
  refine Measurable.and ?_ (zone_joint hq S ha r I).valid
  simp only [Task.asks,group,exists_mem_image]
  exact hq.plain.or (Measurable.exists fun i => measurable_const.and
    (hq.marked.comp (measurable_id.prodMk ((measurable_pi_apply i).comp (stamp_meas ha r)))))

theorem apply_joint (hq : Task.Family (fun e => Q e 1)) (S : Scene)
    {a : E → vector (k+1)} (ha : Measurable a) (r : Fin (k+1) → Fin m)
    (hf : Table F) : Table (fun e => applyGain (Q e) S (a e) r (F e)) := by
  have h := (zone_joint hq S ha r univ).coef
  have h' := (zone_joint hq S ha r (initial r)).coef
  have hd (i) : Measurable fun e => saved (Q e) S (a e) r i := (h' i).sub (h i)
  exact Table.branch (valid_joint hq S ha r univ)
    ((Table.branch (valid_joint hq S ha r (initial r)) (hf.require hd) hf).charge h) Table.dead

theorem build_joint (hq : Task.Family (fun e => Q e 1)) (S : Scene)
    (l : List ℕ) {a : E → vector (Task.size l)} (ha : Measurable a)
    (r : Fin (Task.size l) → Fin m) :
    Table (fun e => build S l (Q e) (a e) r) := by
  induction l generalizing Q with
  | nil =>
    have h : Region (fun e u => (Q e u).A) := hq.test
    simp only [build,leaf]
    exact Table.branch (hq.plain.and h.valid) (Table.start h.coef) Table.dead
  | cons k l ih =>
    let b := fun e (i : Fin (k+1)) => a e (Fin.castAdd (Task.size l) i)
    let s := fun i : Fin (k+1) => r (Fin.castAdd (Task.size l) i)
    have hb : Measurable b := Measurable.of_eval fun _ => (measurable_pi_apply _).comp ha
    let Q' := fun e u => (Q e u).next S (stamped (b e) s u)
    let a' := fun e (i : Fin (Task.size l)) => a e (Fin.natAdd (k+1) i)
    have ha' : Measurable a' := Measurable.of_eval fun _ => (measurable_pi_apply _).comp ha
    have hc := ih (Q := Q') (hq.next S (stamp_meas hb s)) ha' (fun i => r (Fin.natAdd (k+1) i))
    simp only [build]
    exact Table.branch (hq.legal S (stamp_meas hb s)) (apply_joint hq S hb s hc) Table.dead

theorem compile_joint {Q : ℝ → Task} (h : ∀ m, OrderedTask (family Q m)) (S l σ) :
    Table (fun a => compile Q S l a σ) :=
  build_joint (Q := fun _ => family Q (Task.size l)) (h _).borel.const S l measurable_id _

end Clock

end RsaFormal.ForceFront.Fluctuation
