import SoftShelteringPoissonRain.DiskDecision.BinBound

/-! # Combining measurable supersets before taking the original-rain probabilities -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {n : ℕ} {y : Fin n} {R : ℝ}
  {S U : Set (Table (Fin n))} {C C' : ℝ≥0∞}

/-- A positional query may be nonmeasurable. The exhibited envelope is
measurable and works for all time bins and all valid annulus splits. -/
def Tested (R : ℝ) (y : Fin n) (S : Set (Table (Fin n))) (C : ℝ≥0∞) :=
  ∃ A : Set (Table (Fin n)), MeasurableSet A ∧
    (∀ x ∈ S, x ∈ configs (R+4) → Spaced x → x ∈ A) ∧
    ∀ J, y ∈ J → (∀ i ∈ J, i ≤ y) → ∀ z m T,
      localMass z R J y m T (strictPart A) ≤ C * outerPay T J m

theorem Tested.mono (h : Tested R y S C)
    (hs : ∀ x ∈ U, x ∈ configs (R+4) → Spaced x → x ∈ S)
    (hc : C ≤ C') : Tested R y U C' := by
  obtain ⟨A,ha,he,hh⟩ := h
  exact ⟨A,ha,fun x hx hb hd => he x (hs x hx hb hd) hb hd,
    fun J hy hj z m T => (hh J hy hj z m T).trans (mul_le_mul_left hc _)⟩

theorem Tested.empty (R : ℝ) (y : Fin n) : Tested R y ∅ 0 := by
  refine ⟨∅,MeasurableSet.empty,fun _ h => h.elim,?_⟩
  intro J _ _ z m T
  have he : {ω | eventAtBin z R J y m T (strictPart ∅) (raw ω)} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ ⟨_,_,h,_⟩ => h.places.1
  simp [localMass,he]

theorem Tested.iUnion {I : Type} [Countable I] {A : I → Set (Table (Fin n))}
    {c : I → ℝ≥0∞} (h : ∀ i, Tested R y (A i) (c i)) :
    Tested R y (⋃ i, A i) (∑' i, c i) := by
  choose B hb hs hu using h
  refine ⟨⋃ i, B i,MeasurableSet.iUnion hb,?_,?_⟩
  · intro x hx he ht
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,hs i _ hi he ht⟩
  · intro J hy hj z m T
    let D := fun i => {ω | batch z R J y m T (B i) (raw ω)}
    have he : {ω | batch z R J y m T (⋃ i, B i) (raw ω)} ⊆ ⋃ i, D i := by
      rintro ω ⟨q,hq,h',hw⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp h'.places.1
      exact mem_iUnion.mpr ⟨i,q,hq,{h' with places := ⟨hi,h'.places.2⟩},hw⟩
    rw [← ENNReal.tsum_mul_right]
    exact (measure_mono he).trans ((measure_iUnion_le _).trans
      (ENNReal.tsum_le_tsum fun i => hu i J hy hj z m T))

theorem Tested.union (h : Tested R y S C) (h' : Tested R y U C') :
    Tested R y (S ∪ U) (C+C') := by
  have ht (b : Bool) : Tested R y (if b then S else U) (if b then C else C') := by
    cases b
    · exact h'
    · exact h
  have he : (⋃ i : Bool, if i then S else U) = S ∪ U := by
    ext; simp [Bool.exists_bool,or_comm]
  simpa [tsum_fintype,he,add_comm] using Tested.iUnion ht

variable {α : Type} [Fintype α] {K : Set (Table (Fin n))} {f : α → Table (Fin n) → ℝ}
  {c : α → ℝ}

theorem Criterion.local_bound (h : Criterion K f c standard) (R : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ w, (∀ i, w i ≤ ε) →
      ∀ y, Tested R y (slice K f c w) (C*costs w) := by
  obtain ⟨ε,hε,C,hC,hb⟩ := h.priced (widthFactor_pos (R+4)).le
  refine ⟨ε,hε,overhead n*C,ENNReal.mul_ne_top (overhead_finite n) hC,?_⟩
  intro w hw y
  refine ⟨_,h.borel w,fun _ hx _ _ => hx,?_⟩
  intro J hy _ z m T
  rw [mul_assoc (overhead n)]
  exact batch_standard (h.borel w) hy ((hb w hw).rated J) _ _ _

theorem local_late (h : Criterion K f c (specific y)) (h' : Criterion K f c bonus) (R : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ w, (∀ i, w i ≤ ε) →
      Tested R y (slice K f c w) (C*costs w) := by
  obtain ⟨a,ha,u,hu,he⟩ := h.priced (widthFactor_pos (R+4)).le
  obtain ⟨b,hb,v,hv,hf⟩ := h'.priced (widthFactor_pos (R+4)).le
  refine ⟨min a b,lt_min ha hb,overhead n*(u+v),
    ENNReal.mul_ne_top (overhead_finite n) (ENNReal.add_ne_top.mpr ⟨hu,hv⟩),?_⟩
  intro w hw
  refine ⟨_,h.borel w,fun _ hx _ _ => hx,?_⟩
  intro J hy hj z m T
  rw [mul_assoc (overhead n),add_mul]
  exact batch_late (h.borel w) hy hj ((he w (fun i => (hw i).trans (min_le_left _ _))).rated J)
    ((hf w (fun i => (hw i).trans (min_le_right _ _))).rated J) _ _ _

end RsaFormal.ForceFront.DiskDecision
