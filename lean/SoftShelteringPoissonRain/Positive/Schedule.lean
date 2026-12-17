import SoftShelteringPoissonRain.Positive.Bands

/-! # Growth by two conflict distances and one new deterministic band per layer -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

variable {S : Scene} {Ω C : Set Pose} {z : Point} {r d : ℝ} {i k : ℕ}

theorem span_succ (r d : ℝ) (i) : span r d (i+1) = span r d i + 2*d := by
  unfold span
  push_cast
  ring

theorem span_branch (r d : ℝ) (i k) : span r d (i+(k+1)) = span (span r d i + 2*d) d k := by
  unfold span
  push_cast
  ring

theorem span_mono (r : ℝ) (hd : 0 ≤ d) : Monotone (span r d) := by
  intro i j h
  unfold span
  gcongr

namespace Task

/-- The readout radius for level zero is r. Nothing requires the
interior of a spatial pose domain to have positive measure. -/
structure Sweep (Q : Task) (S : Scene) (Ω : Set Pose) (z : Point) (r d : ℝ) (i : ℕ) : Prop where
  valid : Q.Valid
  borel : Q.Borel
  reach : reachBound S d
  domain : Q.D ⊆ Ω
  win : Q.V = Q.D ∩ around z (span r d i)
  band : Q.V ⊆ bandAt Ω z r d i
  guard : ∀ p ∈ Q.A, euclid p.1.2 z + d ≤ span r d i
  marked : ∀ p ∈ Q.mark, euclid p.1.2 z ≤ span r d i
  outer : ∀ j, Q.outer j = around z (span r d (i+(j+1)))

variable {X : Sky} {Q : Task} {x : RowT (k+1)}

theorem Sweep.at_most (h : Q.Sweep S Ω z r d i) {p} (hp : p ∈ Q.V) :
    euclid p.2 z ≤ span r d i := (h.win.subset hp).2

theorem Sweep.sees (h : Q.Sweep S Ω z r d i) : Q.Sees S := by
  refine ⟨fun p hp hD => h.win.symm.subset ⟨hD,h.marked p hp⟩,?_⟩
  intro p hp q hq hs
  refine h.win.symm.subset ⟨hq,(euclid_tri _ p.1.2 _).trans ?_⟩
  rw [add_comm]
  exact (add_le_add le_rfl (h.reach (sym S hs))).trans (h.guard _ hp)

theorem Sweep.next (h : Q.Sweep S Ω z r d i) (hl : Q.legal S x) :
    (Q.next S x).Sweep S Ω z r d (i+1) := by
  refine ⟨next_valid _ _ _,h.borel.next _ _,h.reach,(fun _ hp => h.domain hp.1),
    ?_,?_,?_,(fun _ hp => hp.elim),?_⟩
  · change _ ∩ Q.outer 0 = _
    rw [h.outer]
    rfl
  · rintro p ⟨hd,hp⟩
    rw [h.outer] at hp
    exact ⟨h.domain hd.1,hp,fun h' => hd.2 (.inl (h.win.symm.subset ⟨hd.1,h'⟩))⟩
  · rintro p ⟨hp,_⟩
    rw [span_succ]
    rcases hp with hv|⟨_,j,hj⟩
    · have hd := (euclid_nn _ _).trans (h.reach (self_hit S p.1))
      linarith [h.at_most hv]
    · have hh := (euclid_tri p.1.2 (x j).1.2 z).trans (add_le_add (h.reach hj) (h.at_most (hl.1 j)))
      linarith
  · intro j
    change Q.outer (j+1) = _
    rw [h.outer,show i+(j+1+1) = i+1+(j+1) by omega]

theorem Sweep.bounded (h : Q.Sweep S Ω z r d i) (ht : Turns Ω) :
    Bornology.IsBounded Q.V :=
  (band_bounded ht z r d i).subset h.band

theorem Sweep.length (h : Q.Sweep S Ω z r d i) (ht : Turns Ω)
    (hx : Causal S X) (hd : Distinct X) (hp : Q.pass S X)
    (hn : ∀ n, ¬ Q.cert S n X) :
    ∃ k, ∃ x : RowT (k+1), Q.legal S x ∧ Q.gain S x X ∧
      range x ⊆ X ∧ (Q.next S x).pass S X ∧ ∀ n, ¬ (Q.next S x).cert S n X := by
  have he : ¬ Q.enough S X ∅ := fun h => hn 0 (by rw [cert]; exact .inl h)
  obtain ⟨k,x,hl,hg,hf⟩ := extract h.sees h.borel.localSet (h.bounded ht) hx hd hp he
  have hs := hf.inside.trans (Q.kept_sub S X)
  refine ⟨k,x,hl,hg,hs,hf.requires h.valid hx hd,fun n hc => hn (n+(k+1)) ?_⟩
  rw [cert]
  exact .inr ⟨k,by omega,x,hs,hl,hg,by simpa only [Nat.add_sub_cancel]⟩

end Task

end RsaFormal.ForceFront.Positive
