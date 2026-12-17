import SoftShelteringPoissonRain.DiskDecision.Extract

/-! # From a geometrical witness to one of finitely many local ordered tests -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

abbrev Index (i : ℕ) :=
  Σ n : Fin (capacityAt i+1), Fin n.val × Finset (Fin n.val)

def validIndex {i : ℕ} (c : Index i) : Prop :=
  c.2.1 ∈ c.2.2 ∧ (∀ j ∈ c.2.2, j ≤ c.2.1) ∧ (c.2.2ᶜ).card ≤ shellCap i

def reading (F : Query) (z : Point) (i m : ℕ) (T : ℝ) (c : Index i) (X : Sky) :=
  validIndex c ∧ batch z (radius i) c.2.2 c.2.1 m T (F c.1.val c.2.1) X

def localEvent (F : Query) (z : Point) (i m : ℕ) (T : ℝ) (X : Sky) :=
  ∃ c, reading F z i m T c X

def byCut (z : Point) (X : Sky) (p : Atom) (i : ℕ) (T : ℝ) :=
  ∀ r ∈ observed z X, r.1 ∈ fringe z i → r.2 ≤ p.2 → r.2 ≤ T

variable {i m : ℕ} {T : ℝ} {F : Query} {z : Point} {X : Sky} {p : Atom}

theorem Mention.reading (h : Mention F z X p) (hb : inBin m p)
    (hr : RegularRain (arena z) plane (X ∩ space plane)) (hg : genericTable X)
    (ht : byCut z X p i T) : localEvent F z i m T X := by
  obtain ⟨n,q,he,ho⟩ := sorting (cohort_finite hr p i) (key_inj hr p i)
  have hi : Function.Injective q := fun _ _ he => ho.injective (congrArg (comparisonKey z i) he)
  have hc (j) : q j ∈ cohort z X p i := he.subset (mem_range_self j)
  have hw (j) : q j ∈ observed z X := (hc j).1
  have hh (j) : (q j).1 ∈ halo z (radius i) := (hc j).2.1
  let J := innerList z i q
  have hf (j) (hj : j ∉ J) : (q j).1 ∈ fringe z i :=
    ⟨hh j,fun h' => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j,h'⟩)⟩
  have hn : n ≤ capacityAt i := by
    have h' := halo_cap hr hi hw (s := Finset.univ) (fun j _ => hh j)
    simpa using h'
  have hd : (Jᶜ).card ≤ shellCap i :=
    fringe_cap hr hi hw (fun j hj => hf j (Finset.mem_compl.mp hj))
  obtain ⟨y,hy⟩ := he.symm.subset (h.listed i)
  have hy' : y ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ y,by rw [hy]; exact h.core i⟩
  have hj (j) (hj : j ∈ J) : j ≤ y := by
    apply ho.le_iff_le.mp
    simp only [Function.comp_apply,comparisonKey,ite_eq_left (Finset.mem_filter.mp hj).2,
      ite_eq_left (h.core i),hy]
    exact (hc j).2.2
  let k : Index i := ⟨⟨n,Nat.lt_succ_of_le hn⟩,y,J⟩
  refine ⟨k,⟨hy',hj,hd⟩,?_⟩
  apply (cohort_prefix hr i he ho).occurs hr (range_subset_iff.mpr fun j => (hw j).1.1)
  refine ⟨hi,⟨h.member i he hy,strict_sites hr (fun _ h _ h' => hg _ h.1 _ h'.1) hw hi⟩,
    hh,?_,?_,fun j hj => ht _ (hw j) (hf j hj) (hc j).2.2,?_⟩
  · intro j hj
    rw [coords,len_sub]
    exact (Finset.mem_filter.mp hj).2.2.le
  · exact fun j => ⟨(hr.2.2 (hw j).1).2,((hc j).2.2).trans hb.2⟩
  · change epoch m ≤ 1+(q y).2
    rw [hy]
    exact hb.1

theorem Mention.fallback (h : Mention F z X p) (hb : inBin m p)
    (hr : RegularRain (arena z) plane (X ∩ space plane)) (hg : genericTable X)
    {a C I} (ha : RiskBound a C)
    (hn : ∀ i ∈ I, ¬ byCut z X p i (cutoffTime (threshold m i))) :
    localEvent F z 0 m (epoch (m+1)) X ∧ allRings a z I (threshold m) X := by
  refine ⟨h.reading hb hr hg (fun _ _ _ ht => ht.trans hb.2),?_⟩
  intro i hi
  have he := hn i hi
  unfold byCut at he
  push Not at he
  obtain ⟨q,hq,hf,_,hl⟩ := he
  exact alarm_of_late ha hr hg hq hf hl.le

end RsaFormal.ForceFront.DiskDecision
