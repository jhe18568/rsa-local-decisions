import SoftShelteringPoissonRain.DiskDecision.RingCount

/-! # Extracting all real labels in a comparison window through a designated arrival -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

/-- Position tests indexed by total number of listed labels and by
the particular last label. -/
abbrev Query := (n : ℕ) → Fin n → Set (Table (Fin n))

def observed (z : Point) (X : Sky) := winnersAt (arena z) (X ∩ space plane)

def cohort (z : Point) (X : Sky) (p : Atom) (i : ℕ) :=
  {q ∈ observed z X | (q.1 ∈ halo z (radius i)) ∧ q.2 ≤ p.2}

def comparisonKey (z : Point) (i : ℕ) (p : Atom) :=
  if p.1 ∈ ball z (radius i) then p.2 else -p.2

/-- This quantifier over finite lists lets the geometric witness be
chosen before the comparison window, even if it uses only three labels. -/
structure Mention (F : Query) (z : Point) (X : Sky) (p : Atom) : Prop where
  win : p ∈ observed z X
  near : euclid p.1.2 z ≤ 16
  read : ∀ {n} (q : RowT n) (y : Fin n), q y = p →
    (∀ j, q j ∈ observed z X ∧ (q j).2 ≤ p.2) →
    (∀ r ∈ observed z X, euclid r.1.2 z ≤ 16 → r.2 ≤ p.2 → r ∈ range q) →
    coords z q ∈ F n y

def inBin (m : ℕ) (p : Atom) := epoch m ≤ 1+p.2 ∧ p.2 ≤ epoch (m+1)

def reported (F : Query) (z : Point) (m : ℕ) (X : Sky) :=
  ∃ p, Mention F z X p ∧ inBin m p

variable {z : Point} {X : Sky} {p : Atom} {F : Query}

theorem sorting {A : Sky} (hf : A.Finite) {f : Atom → ℝ} (hi : InjOn f A) :
    ∃ n, ∃ q : RowT n, range q = A ∧ StrictMono (f ∘ q) := by
  let s := (hf.image f).toFinset
  let e := s.orderEmbOfFin rfl
  let q := fun i => Function.invFunOn f A (e i)
  have hh (i) : q i ∈ A ∧ f (q i) = e i :=
    Function.invFunOn_pos ((hf.image f).mem_toFinset.mp (s.orderEmbOfFin_mem rfl i))
  refine ⟨s.card,q,Subset.antisymm (range_subset_iff.mpr fun i => (hh i).1) ?_,?_⟩
  · intro p hp
    have he : f p ∈ range e := by
      rw [show range e = _ from Finset.range_orderEmbOfFin _ rfl]
      exact (hf.image f).mem_toFinset.mpr ⟨p,hp,rfl⟩
    obtain ⟨i,hei⟩ := he
    exact ⟨i,hi (hh i).1 hp ((hh i).2.trans hei)⟩
  · rw [show f ∘ q = e from funext fun i => (hh i).2]
    exact e.strictMono

theorem cohort_finite (h : RegularRain (arena z) plane (X ∩ space plane)) (p i) :
    (cohort z X p i).Finite := by
  by_contra hn
  obtain ⟨s,hs,he⟩ := Set.Infinite.exists_subset_card_eq hn (capacityAt i + 1)
  let q := fun a : ↥s => a.val
  have hi : Function.Injective q := Subtype.val_injective
  have hh := halo_cap (i := i) h hi (fun j => (hs j.2).1)
    (s := Finset.univ) (fun j _ => (hs j.2).2.1)
  rw [Finset.card_univ,Fintype.card_coe,he] at hh
  omega

theorem key_inj (h : RegularRain (arena z) plane (X ∩ space plane)) (p i) :
    InjOn (comparisonKey z i) (cohort z X p i) := by
  intro a ha b hb he
  apply h.2.1 ha.1.1 hb.1.1
  have hp : 0 < a.2 := (h.2.2 ha.1.1).2
  have hq : 0 < b.2 := (h.2.2 hb.1.1).2
  unfold comparisonKey at he
  split_ifs at he <;> linarith

theorem Mention.core (h : Mention F z X p) (i) : p.1 ∈ ball z (radius i) :=
  ⟨h.win.1.2,by linarith [h.near,radius_ge i]⟩

theorem Mention.listed (h : Mention F z X p) (i) : p ∈ cohort z X p i :=
  ⟨h.win,⟨h.win.1.2,by linarith [h.near,radius_ge i]⟩,le_rfl⟩

theorem Mention.member {n : ℕ} (h : Mention F z X p) (i)
    {q : RowT n} (he : range q = cohort z X p i) {y} (hy : q y = p) :
    coords z q ∈ F n y := by
  apply h.read q y hy
  · intro j
    have hh := he.subset (mem_range_self j)
    exact ⟨hh.1,hh.2.2⟩
  · intro r hr hn ht
    exact he.symm.subset ⟨hr,⟨hr.1.2,by linarith [radius_ge i]⟩,ht⟩

def innerList {n} (z : Point) (i : ℕ) (q : RowT n) :=
  Finset.univ.filter fun j => (q j).1 ∈ ball z (radius i)

theorem cohort_prefix {n : ℕ} (h : RegularRain (arena z) plane (X ∩ space plane))
    (i) {q : RowT n} (he : range q = cohort z X p i)
    (ho : StrictMono (comparisonKey z i ∘ q)) :
    Prefix z (radius i) (innerList z i q) q X := by
  constructor
  · intro j hj k ht
    apply ho.lt_iff_lt.mp
    have hp : 0 < (q j).2 := (h.2.2 (he.subset (mem_range_self j)).1.1).2
    have hk : 0 < (q k).2 := (h.2.2 (he.subset (mem_range_self k)).1.1).2
    simp only [Function.comp_apply,comparisonKey,ite_eq_left (Finset.mem_filter.mp hj).2]
    split <;> linarith
  · intro j _ r hr ha ht
    exact he.symm.subset ⟨hr,ha,ht.le.trans (he.subset (mem_range_self j)).2.2⟩

end RsaFormal.ForceFront.DiskDecision
