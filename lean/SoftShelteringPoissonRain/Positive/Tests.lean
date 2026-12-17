import SoftShelteringPoissonRain.Positive.Family

/-! # Joint measurability of adaptive decisions and finite certificates -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

variable {E : Type*} [MeasurableSpace E]

theorem clip_meas {B : E → Sky} (h : Measurable (fun z : E × Atom => z.2 ∈ B z.1))
    {f : E → Sample} (hf : Measurable f) :
    Measurable (fun e => cut (B e) (f e)) := by
  refine Measurable.of_eval fun k => ?_
  exact (keep_joint (D := B) h.setOf).comp
    (f := fun e => (e,f e k)) (measurable_id.prodMk ((measurable_pi_apply _).comp hf))

namespace Task
variable {Q : E → Task} (S : Scene) {f : E → Sample}

theorem Family.clip (h : Family Q) (hf : Measurable f) :
    Measurable (fun e => cut (space (Q e).D) (f e)) :=
  clip_meas (B := fun e => space (Q e).D)
    (h.domain.comp (measurable_fst.prodMk measurable_snd.fst)) hf

theorem Family.search_kept (h : Family Q) (hf : Measurable f) {R : E → Atom → Prop}
    (hm : Measurable (fun z : E × Atom => R z.1 z.2)) :
    Measurable (fun e => ∃ p ∈ (Q e).kept S (raw (f e)), R e p) := by
  let g := fun e => cut (space (Q e).D) (f e)
  have hg : Measurable g := h.clip hf
  have he (e) : (∃ p ∈ (Q e).kept S (raw (f e)), R e p) ↔
      ∃ p ∈ raw (g e), chosen S (raw (g e)) p ∧ R e p := by
    rw [show raw (g e) = _ from raw_cut _ _]
    exact ⟨fun ⟨p,hp,hr⟩ => ⟨p,hp.1,hp.2,hr⟩,fun ⟨p,hp,hc,hr⟩ => ⟨p,⟨hp,hc⟩,hr⟩⟩
  simp_rw [he]
  exact search hg (P := fun e p => chosen S (raw (g e)) p ∧ R e p)
    (((chosen_meas S).comp (hg.prodMap measurable_id)).and hm)

theorem Family.pass (h : Family Q) (hf : Measurable f) :
    Measurable (fun e => (Q e).pass S (raw (f e))) := by
  refine (h.plain.or (h.search_kept S hf (R := fun e p => p ∈ (Q e).mark) h.marked)).and
    (all_marks hf (P := fun e p => p ∈ (Q e).A → stops S ((Q e).kept S (raw (f e))) p)
      (h.test.imp ?_))
  exact (h.comp measurable_fst).search_kept S (hf.comp measurable_fst)
    (R := fun (z : E × Atom) q => q.2 ≤ z.2.2 ∧ S.collide z.2.1 q.1)
    ((measurableSet_le measurable_snd.snd measurable_fst.snd.snd).mem.and
      (hit_comp S measurable_fst.snd.fst measurable_snd.fst).mem)

theorem Family.cert (h : Family Q) (hf : Measurable f) (n : ℕ) :
    Measurable (fun e => (Q e).cert S n (raw (f e))) := by
  induction n using Nat.strong_induction_on generalizing E with
  | h n ih =>
    simp only [Task.cert.eq_1 (n := n)]
    refine (h.empty S hf).or (Measurable.exists fun k => Measurable.exists fun hk =>
      select_n (k+1) hf (A := fun e x => (Q e).legal S x ∧ (Q e).gain S x (raw (f e)) ∧
        ((Q e).next S x).cert S (n-(k+1)) (raw (f e))) ?_)
    have h' : Family (Q ∘ Prod.fst : E × RowT (k+1) → Task) := h.comp measurable_fst
    exact (h'.legal S measurable_snd).and
      ((h'.gain S measurable_snd (hf.comp measurable_fst)).and
        (ih _ (show n-(k+1) < n by omega) (h'.next S measurable_snd) (hf.comp measurable_fst)))

theorem Family.H (h : Family Q) : Measurable (fun e => (Q e).H S) :=
  measurable_measure_prodMk_left (ν := storm)
    ((h.comp (measurable_fst (β := Sample))).pass S measurable_snd).setOf

theorem Family.mass (h : Family Q) (n : ℕ) : Measurable (fun e => (Q e).mass S n) :=
  measurable_measure_prodMk_left (ν := storm)
    ((h.comp (measurable_fst (β := Sample))).cert S measurable_snd n).setOf

variable {U : Task}

theorem Borel.pass (hb : U.Borel) : Measurable (fun ω => U.pass S (raw ω)) :=
  hb.const.pass S measurable_id

theorem Borel.cert (hb : U.Borel) (n) : Measurable (fun ω => U.cert S n (raw ω)) :=
  hb.const.cert S measurable_id n

end Task

end RsaFormal.ForceFront.Positive
