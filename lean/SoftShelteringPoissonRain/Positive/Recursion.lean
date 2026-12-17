import SoftShelteringPoissonRain.Positive.Density

/-! # Positive recursion for the exact test and the total-count truncation -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Task
variable {Q : Task} {S : Scene} {X : Sky} {k l : ℕ}
    {R : ℕ → Task → Sky → Prop}

theorem branch.first_row (hv : Q.Valid) (hx : Causal S X) (hd : Distinct X)
    {P : Task → Sky → Prop} (hs : sound S P) (h : Q.branch S P k X) :
    ∃ x : RowT (k+1), Q.legal S x ∧ Q.gain S x X ∧ Q.first S x X := by
  obtain ⟨x,hi,hl,hg,hc⟩ := h
  exact ⟨x,hl,hg,(first_iff hv hx hd hi hl).mpr (hs (next_valid _ _ _) hx hd hc)⟩

theorem branch_disjoint (hv : Q.Valid) (hx : Causal S X) (hd : Distinct X)
    (hs : ∀ i, sound S (R i))
    (h : Q.branch S (R k) k X) (h' : Q.branch S (R l) l X) : k = l := by
  obtain ⟨x,hx',hg,hf⟩ := h.first_row hv hx hd (hs k)
  obtain ⟨y,hy',hg',hf'⟩ := h'.first_row hv hx hd (hs l)
  exact same_length hx' hy' (same_range hf hf' hg hg')

def step (Q : Task) (S : Scene) (P : Task → ℝ≥0∞) (k : ℕ) :=
  ∫⁻ x : RowT (k+1), if Q.legal S x then Q.delta S x * P (Q.next S x) else 0
    ∂iidArray base (k+1)

theorem account (hv : Q.Valid) (hb : Q.Borel) (U : Set ℕ)
    (hs : ∀ i, sound S (R i)) (hr : ∀ i, supportedBy (R i))
    (hm : ∀ i, Measurable (fun z : RowT (i+1) × Sample => R i (Q.next S z.1) (raw z.2)))
    {P : Sky → Prop} (he : ∀ X, Causal S X → Distinct X →
      (P X ↔ Q.enough S X ∅ ∨ ∃ k ∈ U, Q.branch S (R k) k X)) :
    storm {ω | P (raw ω)} = Q.weight S ∅ +
      ∑' k, U.indicator (fun k => Q.step S (fun L => storm {ω | R k L (raw ω)}) k) k := by
  let A := {ω | Q.enough S (raw ω) ∅}
  let B := fun k => {ω | k ∈ U ∧ Q.branch S (R k) k (raw ω)}
  have hB k : MeasurableSet (B k) :=
    (measurable_const.and (branch_meas hb (hm k))).setOf
  have he' : {ω | P (raw ω)} =ᵐ[storm] A ∪ ⋃ k, B k := by
    filter_upwards [regular S MeasurableSet.univ] with ω h
    apply propext
    simp only [A,B,mem_ofPred_eq,mem_union,mem_iUnion]
    exact he _ h.1 h.2.1
  have hd : Disjoint A (⋃ k, B k) := by
    apply Set.disjoint_left.mpr
    intro ω ha h
    obtain ⟨k,_,x,_,_,hg,_⟩ := mem_iUnion.mp h
    exact hg.not_empty ha
  have hi : Pairwise (Function.onFun (AEDisjoint storm) B) := by
    intro i j hij
    rw [Function.onFun,AEDisjoint,measure_eq_zero_iff_ae_notMem]
    filter_upwards [regular S MeasurableSet.univ] with ω h
    exact fun hh => hij (branch_disjoint hv h.1 h.2.1 hs hh.1.2 hh.2.2)
  rw [measure_congr he',measure_union hd (MeasurableSet.iUnion hB),
    measure_iUnion₀ hi (fun k => (hB k).nullMeasurableSet),
    ← enough_prob hb S countable_empty]
  refine congrArg (storm A + ·) (tsum_congr fun k => ?_)
  by_cases hk : k ∈ U
  · simp only [B,hk,true_and,indicator_of_mem]
    exact branch_price hv hb (hr k) (hs k) (hm k)
  · simp [B,hk,indicator]

theorem recursion (hv : Q.Valid) (hb : Q.Borel) (hw : Q.Sees S)
    (hf : Bornology.IsBounded Q.V) :
    Q.H S = Q.weight S ∅ + ∑' k, Q.step S (fun L => L.H S) k := by
  have he (X : Sky) (hx : Causal S X) (hd : Distinct X) :
      Q.pass S X ↔ Q.enough S X ∅ ∨ ∃ k ∈ (univ : Set ℕ), Q.branch S (fun L => L.pass S) k X := by
    constructor
    · intro hp
      by_cases hn : Q.enough S X ∅
      · exact .inl hn
      obtain ⟨k,x,hl,hg,hh⟩ := extract hw hb.localSet hf hx hd hp hn
      exact .inr ⟨k,trivial,x,hh.inside.trans (Q.kept_sub S X),hl,hg,hh.requires hv hx hd⟩
    · rintro (h|⟨k,_,h⟩)
      · exact enough_mono (empty_subset _) h
      · obtain ⟨x,_,hg,hh⟩ := h.first_row hv hx hd (sound_pass S)
        exact enough_mono hh.inside hg.1
  simpa only [indicator_univ,H] using account (P := Q.pass S) hv hb univ
    (fun _ => sound_pass S) (fun _ => pass_support S)
    (fun _ => (hb.const.next S measurable_fst).pass S measurable_snd) he

/-- The child budget is reduced by k+1, not by one layer. This equality
also handles n=0 and all empty and zero-intensity domains. -/
theorem budget (hv : Q.Valid) (hb : Q.Borel) (S : Scene) (n : ℕ) :
    Q.mass S n = Q.weight S ∅ +
      ∑ k ∈ Finset.range n, Q.step S (fun L => L.mass S (n-(k+1))) k := by
  let R := fun (k : ℕ) (L : Task) => L.cert S (n-(k+1))
  have he (X : Sky) (_hx : Causal S X) (_hd : Distinct X) :
      Q.cert S n X ↔ Q.enough S X ∅ ∨ ∃ k ∈ Iio n, Q.branch S (R k) k X := by
    rw [cert]
    simp only [branch,R,exists_prop,mem_Iio]
  refine (account (P := Q.cert S n) (R := R) hv hb (Iio n)
    (fun _ => sound_cert S _) (fun _ => cert_support S _)
    (fun _ => (hb.const.next S measurable_fst).cert S measurable_snd _) he).trans ?_
  rw [tsum_eq_sum (s := Finset.range n)]
  · exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ hk =>
      indicator_of_mem (show _ ∈ Iio n from Finset.mem_range.mp hk) _)
  · exact fun k hk => indicator_of_notMem (show k ∉ Iio n from fun h => hk (Finset.mem_range.mpr h)) _

end Task

end RsaFormal.ForceFront.Positive
