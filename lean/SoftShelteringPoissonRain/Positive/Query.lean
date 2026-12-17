import SoftShelteringPoissonRain.Positive.Tuples

/-! # A spacetime test and the smaller test left by a chronological block -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

def space (D : Set Pose) := (Prod.fst ⁻¹' D : Sky)

/-- A specified mark itself is removed when tested in a daughter query.
On distinct marks of a tie-free input the weak time inequality is strict. -/
def stops (S : Scene) (Y : Sky) (p : Atom) :=
  ∃ q ∈ Y, q.2 ≤ p.2 ∧ S.collide p.1 q.1

theorem stops_mono {S : Scene} {Y Z : Sky} {p : Atom} (h : Y ⊆ Z)
    (hh : stops S Y p) : stops S Z p := by
  obtain ⟨q,hq,ht,hc⟩ := hh
  exact ⟨q,h hq,ht,hc⟩

theorem stops_pred {S : Scene} {X Y : Sky} {p : Atom} (hd : Distinct X)
    (hy : Y ⊆ X) (hp : p ∈ X) (hn : p ∉ Y) (h : stops S Y p) :
    ∃ q ∈ Y, pred S p q := by
  obtain ⟨q,hq,ht,hc⟩ := h
  exact ⟨q,hq,lt_of_le_of_ne ht (fun e => hn (hd (hy hq) hp e ▸ hq)),hc⟩

/-- A can have infinite volume. The optional mark condition is vacuous
when plain holds. The first outer window is used in the next query. -/
structure Task where
  D : Set Pose
  V : Set Pose
  A : Sky
  plain : Prop
  mark : Sky
  outer : ℕ → Set Pose

namespace Task

variable (Q : Task) (S : Scene) {k : ℕ}

structure Valid : Prop where
  sub : Q.V ⊆ Q.D
  sep : ∀ p ∈ Q.A, p.1 ∉ Q.D

structure Borel : Prop where
  domain : MeasurableSet Q.D
  localSet : MeasurableSet Q.V
  test : MeasurableSet Q.A
  marked : MeasurableSet Q.mark
  windows : ∀ i, MeasurableSet (Q.outer i)

def asks (Y : Sky) := Q.plain ∨ ∃ q ∈ Y, q ∈ Q.mark

def enough (X Y : Sky) := Q.asks Y ∧ ∀ p ∈ X, p ∈ Q.A → stops S Y p

def kept (X : Sky) := winnersAt S (X ∩ space Q.D)

def pass (X : Sky) := Q.enough S X (Q.kept S X)

def cutoff (x : RowT (k+1)) := (x (Fin.last k)).2

def beforeLast (x : RowT (k+1)) := range x ∩ earlier (cutoff x)

def legal (x : RowT (k+1)) :=
  (∀ i, (x i).1 ∈ Q.V) ∧ StrictMono (Prod.snd ∘ x) ∧
    ∀ i j, i ≠ j → ¬ S.collide (x i).1 (x j).1

def gain (x : RowT (k+1)) (X : Sky) :=
  Q.enough S X (range x) ∧ ¬ Q.enough S X (beforeLast x)

/-- The whole readout window and the direct competitors outside it. -/
def layer (x : RowT (k+1)) :=
  Q.V ∪ {p ∈ Q.D | ∃ i, S.collide p (x i).1}

def next (x : RowT (k+1)) : Task where
  D := Q.D \ Q.layer S x
  V := (Q.D \ Q.layer S x) ∩ Q.outer 0
  A := {p | p.1 ∈ Q.layer S x ∧ p.2 < cutoff x ∧ ¬ stops S (range x) p}
  plain := True
  mark := ∅
  outer := fun i => Q.outer (i+1)

def first (x : RowT (k+1)) (X : Sky) :=
  Q.kept S X ∩ {p | p.1 ∈ Q.V ∧ p.2 ≤ cutoff x} = range x

/-- Total budget counts all labels in all layers. No selection is made
in a query solved by the empty prefix. -/
def cert (Q : Task) (S : Scene) (n : ℕ) (X : Sky) : Prop :=
  Q.enough S X ∅ ∨ ∃ k : ℕ, ∃ _h : k < n, ∃ x : RowT (k+1), range x ⊆ X ∧
    Q.legal S x ∧ Q.gain S x X ∧ cert (Q.next S x) S (n-(k+1)) X
termination_by n
decreasing_by omega

def H := storm {ω | Q.pass S (raw ω)}
def mass (n : ℕ) := storm {ω | Q.cert S n (raw ω)}

variable {Q S} {x : RowT (k+1)} {X Y Z : Sky}

theorem enough_mono (h : Y ⊆ Z) (hw : Q.enough S X Y) : Q.enough S X Z := by
  refine ⟨hw.1.imp_right ?_,fun p hp ha => stops_mono h (hw.2 p hp ha)⟩
  exact fun ⟨q,hq,hm⟩ => ⟨q,h hq,hm⟩

theorem next_valid (Q : Task) (S : Scene) (x : RowT (k+1)) : (Q.next S x).Valid :=
  ⟨inter_subset_left,fun _ hp h => h.2 hp.1⟩

theorem layer_sub (h : Q.Valid) (S : Scene) (x : RowT (k+1)) : Q.layer S x ⊆ Q.D :=
  union_subset h.sub (fun _ h' => h'.1)

theorem legal.in_V (h : Q.legal S x) : range x ⊆ space Q.V := range_subset_iff.mpr h.1

theorem legal.in_D (h : Q.legal S x) (hq : Q.Valid) : range x ⊆ space Q.D :=
  fun _ hp => hq.sub (h.in_V hp)

theorem legal.ends (h : Q.legal S x) {p} (hp : p ∈ range x) : p.2 ≤ cutoff x := by
  obtain ⟨i,rfl⟩ := hp
  exact h.2.1.monotone (Fin.le_last i)

theorem legal.inj (h : Q.legal S x) : Function.Injective x :=
  fun _ _ e => h.2.1.injective (congrArg Prod.snd e)

theorem legal.no_hit (h : Q.legal S x) {p q} (hp : p ∈ range x) (hq : q ∈ range x)
    (hn : p ≠ q) : ¬ S.collide p.1 q.1 := by
  obtain ⟨i,rfl⟩ := hp
  obtain ⟨j,rfl⟩ := hq
  exact h.2.2 i j fun e => hn (congrArg x e)

theorem next_avoids (Q : Task) (S : Scene) (x : RowT (k+1)) {p q : Atom}
    (hp : p.1 ∈ (Q.next S x).D) (hq : q ∈ range x) : ¬ S.collide p.1 q.1 := by
  obtain ⟨i,rfl⟩ := hq
  exact fun hc => hp.2 (.inr ⟨hp.1,i,hc⟩)

end Task

end RsaFormal.ForceFront.Positive
