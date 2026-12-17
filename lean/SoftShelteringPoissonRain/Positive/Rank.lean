import SoftShelteringPoissonRain.Positive.Bill

/-! # Chronological ranks fix every geometric test across all positive spacings -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Clocks
variable {m n k : ℕ} {a : vector n} {r : Fin n → Fin m} {I : Set (Fin n)}
    {u v : Vec m} {Q : Vec m → Task} {S : Scene}

def stamped (a : vector n) (r : Fin n → Fin m) (u : Vec m) : RowT n :=
  fun i => (a i,clock u (r i))

def group (a : vector n) (r : Fin n → Fin m) (I : Set (Fin n)) (u : Vec m) :=
  stamped a r u '' I

def initial (r : Fin (k+1) → Fin m) := {i | r i < r (Fin.last k)}

theorem group_all (a : vector n) (r : Fin n → Fin m) (u : Vec m) :
    group a r univ u = range (stamped a r u) := image_univ

theorem group_before (a : vector (k+1)) (r : Fin (k+1) → Fin m) (hu : positive u) :
    group a r (initial r) u = Task.beforeLast (stamped a r u) := by
  ext p
  exact ⟨by rintro ⟨i,hi,rfl⟩; exact ⟨⟨i,rfl⟩,clock_mono hu hi⟩,
    by rintro ⟨⟨i,rfl⟩,hi⟩; exact ⟨i,(clock_mono hu).lt_iff_lt.mp hi,rfl⟩⟩

theorem group_count (a : vector n) (r : Fin n → Fin m) (I : Set (Fin n)) (u) :
    (group a r I u).Countable := ((Set.toFinite I).image _).countable

theorem group_stops (S : Scene) (a : vector n) (r : Fin n → Fin m) (I : Set (Fin n)) (p : Pose)
    {s t : ℝ} (he : ∀ i, clock u i ≤ s ↔ clock v i ≤ t) :
    stops S (group a r I u) (p,s) ↔ stops S (group a r I v) (p,t) := by
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩,hh,hc⟩
    exact ⟨_,⟨i,hi,rfl⟩,(he _).mp hh,hc⟩
  · rintro ⟨_,⟨i,hi,rfl⟩,hh,hc⟩
    exact ⟨_,⟨i,hi,rfl⟩,(he _).mpr hh,hc⟩

structure OrderedTask (Q : Vec m → Task) : Prop where
  borel : (Q 1).Borel
  domain : ∀ ⦃u⦄, positive u → (Q u).D = (Q 1).D
  window : ∀ ⦃u⦄, positive u → (Q u).V = (Q 1).V
  outer : ∀ ⦃u⦄, positive u → (Q u).outer = (Q 1).outer
  plain : ∀ ⦃u⦄, positive u → ((Q u).plain ↔ (Q 1).plain)
  mark : ∀ ⦃u⦄, positive u → ∀ p i, (p,clock u i) ∈ (Q u).mark ↔ (p,clock 1 i) ∈ (Q 1).mark
  test : Stable (fun u => (Q u).A)

theorem OrderedTask.ask (h : OrderedTask Q) (hu : positive u) :
    (Q u).asks (group a r I u) ↔ (Q 1).asks (group a r I 1) := by
  refine or_congr (h.plain hu) ?_
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩,hh⟩; exact ⟨_,⟨i,hi,rfl⟩,(h.mark hu _ _).mp hh⟩
  · rintro ⟨_,⟨i,hi,rfl⟩,hh⟩; exact ⟨_,⟨i,hi,rfl⟩,(h.mark hu _ _).mpr hh⟩

theorem OrderedTask.forbids (h : OrderedTask Q) (S : Scene) (a : vector n)
    (r : Fin n → Fin m) (I) :
    Stable (fun u => (Q u).forbidden S (group a r I u)) :=
  fun _ _ hu hv p s t he => and_congr (h.test hu hv p s t he) (not_congr (group_stops _ _ _ _ _ he))

variable {a : vector (k+1)} {r : Fin (k+1) → Fin m}

theorem OrderedTask.legal (h : OrderedTask Q) (hu : positive u) :
    (Q u).legal S (stamped a r u) ↔ (Q 1).legal S (stamped a r 1) := by
  have he {v : Vec m} (hv : positive v) :
      StrictMono (Prod.snd ∘ stamped a r v) ↔ StrictMono r :=
    ⟨fun h _ _ e => (clock_mono hv).lt_iff_lt.mp (h e),
      fun h => (clock_mono hv).comp h⟩
  simp only [Task.legal,h.window hu,he hu,he (ones m)]
  rfl

theorem OrderedTask.layer (h : OrderedTask Q) (hu : positive u) :
    (Q u).layer S (stamped a r u) = (Q 1).layer S (stamped a r 1) := by
  simp only [Task.layer,stamped,h.window hu,h.domain hu]

theorem OrderedTask.next (h : OrderedTask Q) (S : Scene)
    (a : vector (k+1)) (r : Fin (k+1) → Fin m) :
    OrderedTask (fun u => (Q u).next S (stamped a r u)) := by
  refine ⟨h.borel.next _ _,?_,?_,?_,fun _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl,?_⟩
  · intro u hu
    simp only [Task.next,h.domain hu,h.layer hu]
  · intro u hu
    simp only [Task.next,h.domain hu,h.layer hu,h.outer hu]
  · intro u hu
    simp only [Task.next,h.outer hu]
  · intro u v hu hv p s t he
    have ht : s < Task.cutoff (stamped a r u) ↔ t < Task.cutoff (stamped a r v) := by
      rw [lt_iff_not_ge,lt_iff_not_ge]
      exact not_congr (he _)
    have hs := group_stops S a r univ p he
    rw [group_all,group_all] at hs
    simp only [Task.next,mem_ofPred_eq,h.layer hu,h.layer hv,ht,hs]

end Clocks

end RsaFormal.ForceFront.Positive
