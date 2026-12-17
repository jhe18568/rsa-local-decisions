import SoftShelteringPoissonRain.Positive.Gain

/-! # Compiling the actual prefix weights to a finite system of pending rows -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Clocks
variable {m : ℕ} {Q : Vec m → Task} {u : Vec m}

def build (S : Scene) : (l : List ℕ) → (Vec m → Task) →
    vector (Task.size l) → (Fin (Task.size l) → Fin m) → Form m
  | [],Q,_,_ => leaf Q
  | k::l,Q,a,r =>
    let b : vector (k+1) := fun i => a (Fin.castAdd (Task.size l) i)
    let s := fun i : Fin (k+1) => r (Fin.castAdd (Task.size l) i)
    if (Q 1).legal S (stamped b s 1) then
      applyGain Q S b s
        (build S l (fun u => (Q u).next S (stamped b s u))
          (fun i => a (Fin.natAdd (k+1) i)) (fun i => r (Fin.natAdd (k+1) i)))
    else Form.dead m

theorem build_nn (S : Scene) (l : List ℕ) (a : vector (Task.size l))
    (r : Fin (Task.size l) → Fin m) : (build S l Q a r).Nonneg := by
  induction l generalizing Q with
  | nil => exact leaf_nn Q
  | cons k l ih =>
    rw [build]
    split
    · exact gain_nn _ _ _ _ (ih _ _)
    · exact Form.dead_nn _

theorem build_eval (h : OrderedTask Q) (S : Scene) (l : List ℕ) (a : vector (Task.size l))
    (r : Fin (Task.size l) → Fin m) (hu : positive u) :
    Task.term S l (Q u) (stamped a r u) = (build S l Q a r).run u := by
  induction l generalizing Q with
  | nil => exact leaf_eval h S hu
  | cons k l ih =>
    let b : vector (k+1) := fun i => a (Fin.castAdd (Task.size l) i)
    let s := fun i : Fin (k+1) => r (Fin.castAdd (Task.size l) i)
    let Q' := fun u => (Q u).next S (stamped b s u)
    let a' := fun i : Fin (Task.size l) => a (Fin.natAdd (k+1) i)
    let r' := fun i : Fin (Task.size l) => r (Fin.natAdd (k+1) i)
    rw [Task.term,build]
    change (if (Q u).legal S (stamped b s u) then (Q u).delta S (stamped b s u) *
        Task.term S l (Q' u) (stamped a' r' u) else 0) =
      (if (Q 1).legal S (stamped b s 1) then applyGain Q S b s (build S l Q' a' r')
      else Form.dead m).run u
    rw [h.legal hu,ih (h.next S b s) a' r',gain_eval h S b s _ hu]
    split
    · rfl
    · exact (Form.run_dead u).symm

variable {Ω C : Set Pose}

theorem root_hit (ho : MeasurableSet Ω) (hc : MeasurableSet C) (z r d) (m : ℕ) :
    OrderedTask (fun _ : Vec m => hit Ω C ⊤ z r d) := by
  refine ⟨hit_borel ho hc _ _ _ _,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
    fun _ _ => Iff.rfl,?_,fun _ _ _ _ _ _ _ _ => Iff.rfl⟩
  intro u hu p i
  simp [hit,space]

theorem root_miss (ho : MeasurableSet Ω) (hc : MeasurableSet C) (z r d) (m : ℕ) :
    OrderedTask (fun _ : Vec m => miss Ω C ⊤ z r d) := by
  refine ⟨miss_borel ho hc _ _ _ _,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
    fun _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl,?_⟩
  intro u v hu hv p s t ht
  simp [miss,space]

end Clocks

end RsaFormal.ForceFront.Positive
