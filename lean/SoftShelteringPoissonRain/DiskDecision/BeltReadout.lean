import SoftShelteringPoissonRain.DiskDecision.Unweight

/-! # A real prefix through the selected last label supplies a canonical weighted term -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {n i : ℕ} {y : Fin n} {J : Finset (Fin n)} {S A : Set (Table (Fin n))}
    {z : Point} {I : Finset ℕ} {q : RowT n} {F : Query} {p : Atom} {X : Sky}

def beltTerm (z : Point) (I : Finset ℕ) (i : ℕ) (y : Fin n) (J : Finset (Fin n))
    (S : Set (Table (Fin n))) (ω : Sample) :=
  if i = 0 then firstWeight z I y (sliceRows J (beltPoses z i J S)) 1 ω
  else physicalWeight z i y (tilt i) (sliceRows J (beltPoses z i J S)) 1 ω

theorem beltTerm_meas (hs : MeasurableSet S) (z I i y J) : Measurable (beltTerm z I i y J S) := by
  have h := sliceRows_meas J (beltPoses_meas hs z i J)
  unfold beltTerm
  split
  · exact firstWeight_meas _ _ _ h measurable_one
  · exact physicalWeight_meas _ _ _ _ h measurable_one

theorem beltTerm_eq (I) {ω : Sample} (hd : Distinct (raw ω)) (hs : MeasurableSet S)
    (hr : prefixRows z i y q (raw ω)) (hp : poseTable q ∈ beltPoses z i J S) :
    beltTerm z I i y J S ω = timeWeight (q y).2 * beltWeight z I (raw ω) (q y).2 i := by
  let D := sliceRows J (beltPoses z i J S)
  have hm : MeasurableSet D := sliceRows_meas _ (beltPoses_meas hs z i J)
  have he : innerList z i q = J := hp.2.1.slots (stamps q)
  have hh : designated z i y D q (raw ω) :=
    ⟨⟨hp,hr.1,he ▸ canonical_order hr⟩,hr⟩
  have hx : range q ⊆ raw ω := fun _ h => (hr.2.2.subset h).1.1.1
  have h₁ := cutTime_eq hd hm hh
  have h₂ := (designated_unique z i y hm).sole hd hx hh
  unfold D at h₁ h₂
  rw [beltTerm,beltWeight]
  split
  · rename_i hi
    subst i
    simp only [firstWeight,physicalWeight,h₁,h₂,tilt,ite_true,Pi.one_apply,one_mul,mul_assoc]
  · simp only [physicalWeight,h₁,h₂,Pi.one_apply,one_mul,mul_one]

theorem poses_enlarge
    (ha : ∀ x ∈ S, x ∈ configs (radius i+4) → Spaced x → x ∈ A) :
    beltPoses z i J S ⊆ beltPoses z i J A := by
  intro x hx
  have hc : relative z x ∈ configs (radius i+4) := by
    intro j
    rw [relative,← show ∀ a : Point, len a = euclid a 0 from fun _ => rfl,len_sub]
    exact (hx.2.1.1 j).2.le
  exact ⟨⟨ha _ hx.1.1 hc (fun j k hn => (hx.1.2 j k hn).le),hx.1.2⟩,hx.2⟩

abbrev SlotIndex (i : ℕ) := {c : Index i // validIndex c}

/-- Every eligible mark has exactly one full table at this cutoff. The
configuration of the first ring enters with its actual packing bound,
irrespective of the size of the outer table. -/
theorem Mention.belt_table (h : Mention F z X p) (i)
    (hr : RegularRain (arena z) plane (X ∩ space plane)) (hg : genericTable X) :
    ∃ c : SlotIndex i, ∃ q : RowT c.val.1.val, q c.val.2.1 = p ∧
      prefixRows z i c.val.2.1 q X ∧
      poseTable q ∈ beltPoses z i c.val.2.2 (F c.val.1 c.val.2.1) := by
  obtain ⟨n,q,he,ho⟩ := sorting (cohort_finite hr p i) (key_inj hr p i)
  have hi := ho.injective.of_comp
  have hc (j) : q j ∈ cohort z X p i := he.subset (mem_range_self j)
  have hw (j) : q j ∈ observed z X := (hc j).1
  have hh (j) : (q j).1 ∈ halo z (radius i) := (hc j).2.1
  let J := innerList z i q
  have hf (j) (hj : j ∉ J) : (q j).1 ∈ fringe z i :=
    ⟨hh j,fun h' => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j,h'⟩)⟩
  have hn : n ≤ capacityAt i := by
    simpa using halo_cap hr hi hw (s := Finset.univ) (fun j _ => hh j)
  have hd : (Jᶜ).card ≤ shellCap i :=
    fringe_cap hr hi hw (fun j hj => hf j (Finset.mem_compl.mp hj))
  obtain ⟨y,hy⟩ := he.symm.subset (h.listed i)
  have hy' : y ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ y,by rw [hy]; exact h.core i⟩
  have hj (j) (hj : j ∈ J) : j ≤ y := by
    apply ho.le_iff_le.mp
    simp only [Function.comp_apply,comparisonKey,ite_eq_left (Finset.mem_filter.mp hj).2,
      ite_eq_left (h.core i),hy]
    exact (hc j).2.2
  let k : SlotIndex i := ⟨⟨⟨n,Nat.lt_succ_of_le hn⟩,y,J⟩,hy',hj,hd⟩
  have ht : prefixRows z i y q X :=
    ⟨fun j => (hr.2.2 (hw j).1).2,ho,by rw [hy]; exact he⟩
  have hu : (ringSlots z 0 q).card ≤ capacityAt 0 :=
    halo_cap hr hi hw (fun j hj => (show (q j).1 ∈ fringe z 0 from
      (Finset.mem_filter.mp hj).2).1)
  refine ⟨k,q,hy,ht,⟨h.member i he hy,
    strict_sites hr (fun _ h _ h' => hg _ h.1 _ h'.1) hw hi⟩,⟨hh,?_⟩,hu⟩
  intro j
  exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,
    fun h => (Finset.mem_filter.mp h).2⟩

end RsaFormal.ForceFront.DiskDecision
