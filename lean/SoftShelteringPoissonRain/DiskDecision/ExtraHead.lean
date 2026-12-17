import SoftShelteringPoissonRain.DiskDecision.Radial

/-! # A virtual last head certifies the radius rank at an unfilled circle -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {ι : Type}

def appendSite (x : Table ι) (p : Point) : Table (Option ι)
  | none => p
  | some i => x i

def appendStress (f : Stress ι) (w : ι → ℝ) : Stress (Option ι)
  | none, none => 0
  | none, some i => -w i
  | some i, none => -w i
  | some i, some j => f i j

def appendHeads (H : Finset ι) : Finset (Option ι) := insert none (H.image some)

variable {x : Table ι} {p : Point} {w : ι → ℝ} {H : Finset ι} {f : Stress ι}

theorem append_inj (h : Function.Injective x) (hp : ∀ i, x i ≠ p) :
    Function.Injective (appendSite x p) := by
  rintro (_|i) (_|j) he
  · rfl
  · exact ((hp _) he.symm).elim
  · exact ((hp _) he).elim
  · exact congrArg _ (h he)

theorem append_card (h : H.card ≤ 2) : (appendHeads H).card ≤ 3 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_image_le.trans h) 1)

variable [Fintype ι]

theorem append_ok (hr : Radial x p w) (hs : Supported x H f) :
    Supported (appendSite x p) (appendHeads H) (appendStress f w) := by
  constructor
  · rintro (_|i) (_|j) <;> first | rfl | exact hs.1 _ _
  · rintro (_|i) (_|j) h
    · exact (h rfl).elim
    · exact ⟨hr.unit j (neg_ne_zero.mp h),.inl (Finset.mem_insert_self _ _)⟩
    · exact ⟨(euclid_sym _ _).trans (hr.unit i (neg_ne_zero.mp h)),.inr
        (Finset.mem_insert_self _ _)⟩
    · exact ⟨(hs.2 i j h).1,(hs.2 i j h).2.imp
        (fun he => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ he))
        (fun he => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ he))⟩

theorem append_zero (hr : Radial x p w) (he : loads x f = radiusRow x p w) :
    loads (appendSite x p) (appendStress f w) = 0 := by
  funext i
  cases i with
  | none =>
    rw [loads,Fintype.sum_option]
    simp only [appendStress,appendSite,zero_smul,zero_add,neg_smul,← smul_neg,neg_sub,Pi.zero_apply]
    exact hr.zero_sum
  | some i =>
    rw [loads,Fintype.sum_option]
    have hi := congrFun he i
    simp only [loads,radiusRow] at hi
    simp only [appendStress,appendSite,neg_smul,hi,neg_add_cancel,Pi.zero_apply]

variable [LinearOrder ι] {E : Edges ι}

theorem radius_independent (h : Contact x E) (hc : (heads E).card ≤ 2)
    (hr : Radial x p w) (hp : ∀ i, x i ≠ p) :
    radiusRow x p w ∉ Submodule.span ℝ (rows x E) := by
  intro he
  obtain ⟨f,hf,he⟩ := stress_of_mem he
  have hz := zero_stress (append_inj h.inj hp) (append_card hc)
    (append_ok hr (supported_stress h hf)) (append_zero hr he)
  obtain ⟨i,hi⟩ := hr.some_weight
  have hh : -w i = 0 := congrFun (congrFun hz none) (some i)
  exact hi (neg_eq_zero.mp hh)

/-- The guard condition is imposed on every label in the table.
It would fail for a centre accepted into the old hole. -/
theorem radius_rank (h : Contact x E) (hr : Radial x p w) (hp : ∀ i, x i ≠ p) :
    weight E + 1 + min (heads E).card 2 ≤
      rowRank (insert (radiusRow x p w) (rows x E)) := by
  have hm := contact_rank h
  by_cases hc : (heads E).card ≤ 2
  · have hs := rank_step (radius_independent h hc hr hp)
    omega
  · have hs := rank_mono (subset_insert (radiusRow x p w) (rows x E))
    omega

end RsaFormal.ForceFront.DiskDecision
