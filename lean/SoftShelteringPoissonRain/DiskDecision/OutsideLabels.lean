import SoftShelteringPoissonRain.DiskDecision.ProbeFamily

/-! # One majorant for all finite choices of exterior winners through any time -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {z : Point} {a : ℝ} {I : Finset ℕ} {C : ℝ≥0∞} {s : Finset Atom} {X : Sky}

/-- Each ring is measured on the same complete physical configuration.
When all indices are positive the first comparison halo is excluded. -/
def ringMembers (z : Point) (I : Finset ℕ) (X : Sky) (t : ℝ) :=
  {p ∈ observed z X | (∃ i ∈ I, p.1 ∈ fringe z i) ∧ p.2 ≤ t}

theorem member_finite (hr : RegularRain (arena z) plane (X ∩ space plane))
    (I : Finset ℕ) (t) : (ringMembers z I X t).Finite := by
  have hf (i : ℕ) : {p ∈ observed z X | p.1 ∈ fringe z i}.Finite := by
    by_contra hn
    obtain ⟨U,hu,he⟩ := Set.Infinite.exists_subset_card_eq hn (shellCap i+1)
    have hi : Function.Injective (fun j : ↥U => j.val) := Subtype.val_injective
    have hm := fringe_cap (s := Finset.univ) (i := i) hr hi (fun j => (hu j.2).1)
      (fun j _ => (hu j.2).2)
    rw [Finset.card_univ,Fintype.card_coe,he] at hm
    omega
  refine (I.finite_toSet.biUnion (fun i _ => hf i)).subset ?_
  rintro p ⟨hp,⟨i,hi,hg⟩,_⟩
  exact mem_iUnion₂.mpr ⟨i,hi,hp,hg⟩

theorem assign_probes (z : Point) (s : Finset Atom) (hs : spread s)
    (hr : ∀ p ∈ s, ∃ i ∈ I, p.1 ∈ fringe z i) :
    ∃ f : Atom → Point, InjOn f (s : Set Atom) ∧ s.image f ∈ families I ∧
      ∀ p ∈ s, euclid (p.1.2-z) (f p) ≤ 1 := by
  have hh (p : Atom) (hp : p ∈ s) :
      ∃ y ∈ I.biUnion probes, euclid (p.1.2-z) y ≤ 1 := by
    obtain ⟨i,hi,he⟩ := hr p hp
    have hx : p.1.2-z ∈ ring i := by
      change len (p.1.2-z) ∈ Icc (radius i) (radius i+4)
      rw [len_sub]
      exact ⟨(fringe_in he).1,(fringe_in he).2.le⟩
    obtain ⟨y,hy,hz⟩ := (cover_ring i).choose_spec.2 _ hx
    exact ⟨y,Finset.mem_biUnion.mpr ⟨i,hi,hy⟩,hz⟩
  choose! f hf hd using hh
  have he (p) (hp : p ∈ s) (q) (hq : q ∈ s) (h : p ≠ q) : 14 < euclid (f p) (f q) := by
    have hm : 16 < euclid p.1.2 q.1.2 := hs hp hq h
    rw [← dist_shift _ _ z] at hm
    have hg := euclid_tri (p.1.2-z) (f p) (q.1.2-z)
    have hk := euclid_tri (f p) (f q) (q.1.2-z)
    rw [euclid_sym (f q)] at hk
    linarith [hd p hp,hd q hq]
  refine ⟨f,?_,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,?_⟩,hd⟩
  · intro p hp q hq heq
    by_contra hn
    have ht := he p hp q hq hn
    rw [heq,zero_dist] at ht
    norm_num at ht
  · intro y hy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
    exact hf p hp
  · intro x hx y hy hn
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
    exact he p hp q hq (mt (congrArg f) hn)

/-- The exponent does not shrink as more annuli are added. -/
theorem majorizes_log (ha : RiskBound a C)
    (hr : RegularRain (arena z) plane (X ∩ space plane)) (hg : genericTable X)
    (hw : ∀ p ∈ s, p ∈ observed z X) (hs : ∀ p ∈ s, ∃ i ∈ I, p.1 ∈ fringe z i) :
    ENNReal.ofReal (exp (exteriorPower * ∑ p ∈ s, lateLog p)) ≤ majorant a z I X := by
  obtain ⟨U,hU,hu,hm⟩ := sparse_labels hr s hw
  obtain ⟨f,hf,he,hx⟩ := assign_probes (I := I) z U hu (fun _ hp => hs _ (hU hp))
  refine (ENNReal.ofReal_le_ofReal (sparse_charge hm)).trans (le_trans ?_
    (Finset.single_le_sum (f := fun S => familyCost a z S X) (fun _ _ => bot_le) he))
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le),familyCost,Finset.prod_image hf]
  exact Finset.prod_le_prod fun p hp => probeCost_covers ha hr hg (hw p (hU hp)) (hx p hp)

def logScore (z : Point) (I : Finset ℕ) (X : Sky) (t : ℝ) :=
  ∑' p : ↥(ringMembers z I X t), ENNReal.ofReal (lateLog p.val)

def ringWeight (z : Point) (I : Finset ℕ) (X : Sky) (t : ℝ) :=
  ENNReal.ofReal (exp (exteriorPower * (logScore z I X t).toReal))

theorem logScore_eq (hr : RegularRain (arena z) plane (X ∩ space plane)) (I t) :
    logScore z I X t = ENNReal.ofReal
      (∑ p ∈ (member_finite hr I t).toFinset, lateLog p) := by
  let hf := member_finite hr I t
  let := hf.fintype
  rw [logScore,tsum_fintype,ENNReal.ofReal_sum_of_nonneg
    (fun _ hp => lateLog_nonneg hr (hf.mem_toFinset.mp hp).1)]
  exact Finset.sum_bij (fun p _ => p.val) (fun p _ => hf.mem_toFinset.mpr p.2)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun p hp => ⟨⟨p,hf.mem_toFinset.mp hp⟩,Finset.mem_univ _,rfl⟩) (fun _ _ => rfl)

theorem weight_bound (ha : RiskBound a C)
    (hr : RegularRain (arena z) plane (X ∩ space plane)) (hg : genericTable X) (I t) :
    ringWeight z I X t ≤ majorant a z I X := by
  have hf := member_finite hr I t
  have hw (p) (hp : p ∈ hf.toFinset) := (hf.mem_toFinset.mp hp).1
  rw [ringWeight,logScore_eq hr,ENNReal.toReal_ofReal
    (Finset.sum_nonneg (fun p hp => lateLog_nonneg hr (hw p hp)))]
  exact majorizes_log ha hr hg hw (fun _ hp => (hf.mem_toFinset.mp hp).2.1)

end RsaFormal.ForceFront.DiskDecision
