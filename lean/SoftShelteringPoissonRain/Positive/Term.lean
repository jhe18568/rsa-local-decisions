import SoftShelteringPoissonRain.Positive.Denominator

/-! # Integrals for specified lists of nonempty block sizes -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Task
variable {E : Type*} [MeasurableSpace E] {S : Scene} {Q : E → Task}
    {k : ℕ}

theorem Family.weight_empty (h : Family Q) (S : Scene) :
    Measurable (fun e => (Q e).weight S ∅) := by
  simp_rw [fun e => (enough_prob (h.borel e) S countable_empty).symm]
  exact measurable_measure_prodMk_left
    ((h.comp (measurable_fst (β := Sample))).empty S measurable_snd).setOf

theorem Family.delta (h : Family Q) (S : Scene) {x : E → RowT (k+1)} (hx : Measurable x) :
    Measurable (fun e => (Q e).delta S (x e)) := by
  unfold Task.delta
  simp_rw [fun e => (gain_prob (h.borel e) S (x e)).symm]
  exact measurable_measure_prodMk_left ((h.comp (measurable_fst (β := Sample))).gain S
    (hx.comp measurable_fst) measurable_snd).setOf

/-- Each entry k stands for one block of length k+1. -/
def size : List ℕ → ℕ
  | [] => 0
  | k::l => (k+1) + size l

def front {k n} (x : RowT (k+n)) : RowT k := fun i => x (Fin.castAdd n i)
def back {k n} (x : RowT (k+n)) : RowT n := fun i => x (Fin.natAdd k i)

def term (S : Scene) : (l : List ℕ) → Task → RowT (size l) → ℝ≥0∞
  | [],Q,_ => Q.weight S ∅
  | k::l,Q,x =>
    let y := front (k := k+1) (n := size l) x
    if Q.legal S y then Q.delta S y * term S l (Q.next S y) (back (k := k+1) x) else 0

def total (Q : Task) (S : Scene) (l : List ℕ) :=
  ∫⁻ x, term S l Q x ∂iidArray base (size l)

theorem Family.term (h : Family Q) (S : Scene) (l : List ℕ)
    {x : E → RowT (size l)} (hx : Measurable x) :
    Measurable (fun e => Task.term S l (Q e) (x e)) := by
  induction l generalizing Q with
  | nil => exact h.weight_empty S
  | cons k l ih =>
    have hf : Measurable (fun e => front (k := k+1) (n := size l) (x e)) :=
      Measurable.of_eval fun _ => (measurable_pi_apply _).comp hx
    have hb : Measurable (fun e => back (k := k+1) (n := size l) (x e)) :=
      Measurable.of_eval fun _ => (measurable_pi_apply _).comp hx
    exact Measurable.ite (h.legal S hf).setOf ((h.delta S hf).mul
      (ih (h.next S hf) hb)) measurable_const

theorem Family.total (h : Family Q) (S : Scene) (l : List ℕ) :
    Measurable (fun e => (Q e).total S l) :=
  ((h.comp (measurable_fst (β := RowT (size l)))).term S l measurable_snd).lintegral_prod_right'

theorem split_preserving (k n) :
    MeasurePreserving (fun x : RowT (k+n) => (front x,back x))
      (iidArray base (k+n)) ((iidArray base k).prod (iidArray base n)) := by
  let e : Fin k ⊕ Fin n ≃ Fin (k+n) := finSumFinEquiv
  have he := (measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ Fin n => base)).comp
    (measurePreserving_piCongrLeft (fun _ => base) e.symm)
  have eq (x : RowT (k+n)) :
      MeasurableEquiv.piCongrLeft (fun _ => Atom) e.symm x = fun j => x (e j) := by
    funext j
    simp only [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply,eq_rec_constant,
      Equiv.symm_symm]
  simp only [Function.comp_def,eq] at he
  exact he

variable {U : Task}

theorem total_nil (U : Task) (S : Scene) : U.total S [] = U.weight S ∅ := by
  change (∫⁻ _ : RowT 0, U.weight S ∅ ∂Measure.pi (fun _ : Fin 0 => base)) = _
  rw [Measure.pi_of_empty _ (Fin.elim0 : RowT 0),lintegral_dirac]

theorem total_cons (hb : U.Borel) (S : Scene) (k : ℕ) (l : List ℕ) :
    U.total S (k::l) = U.step S (fun Q => Q.total S l) k := by
  let f := fun z : RowT (k+1) × RowT (size l) =>
    if U.legal S z.1 then U.delta S z.1 * term S l (U.next S z.1) z.2 else 0
  have hf : Measurable f :=
    Measurable.ite (hb.const.legal S measurable_fst).setOf
      ((hb.const.delta S measurable_fst).mul
        ((hb.const.next S measurable_fst).term S l measurable_snd)) measurable_const
  refine ((split_preserving _ _).lintegral_comp hf).trans ((lintegral_prod _ hf.aemeasurable).trans ?_)
  apply lintegral_congr
  intro x
  by_cases hl : U.legal S x
  · simp only [f,hl,ite_true]
    exact lintegral_const_mul _ ((hb.next S x).const.term S l measurable_id)
  · simp [f,hl]

end Task

end RsaFormal.ForceFront.Positive
