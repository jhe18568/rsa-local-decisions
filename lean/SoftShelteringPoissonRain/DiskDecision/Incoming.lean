import SoftShelteringPoissonRain.DiskDecision.EdgeRank

/-! # Incoming degrees and a deletion recurrence for the clock exponent -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {ι : Type} [LinearOrder ι] {E : Edges ι} {j : ι}

def incoming (E : Edges ι) (j : ι) := (E.filter fun e => e.2 = j).image Prod.fst

def fee (d : ℕ) := min 2 (d-1)

def weight (E : Edges ι) := ∑ j ∈ heads E, fee (incoming E j).card

def dropHead (E : Edges ι) (j : ι) := E.filter fun e => e.2 ≠ j

@[simp] theorem mem_incoming {i : ι} : i ∈ incoming E j ↔ (i,j) ∈ E := by
  constructor
  · intro hi
    obtain ⟨⟨a,b⟩,hm,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hu,hb⟩ := Finset.mem_filter.mp hm
    change b = j at hb
    subst b
    exact hu
  · intro he
    exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨he,rfl⟩,rfl⟩

theorem incoming_card (E : Edges ι) (j : ι) :
    (incoming E j).card = (E.filter fun e => e.2 = j).card :=
  Finset.card_image_of_injOn (fun _ ha _ hb h => Prod.ext h
    ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))

theorem head_iff : j ∈ heads E ↔ (incoming E j).Nonempty := by
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,he,rfl⟩ := Finset.mem_image.mp h
    exact ⟨i,mem_incoming.mpr he⟩
  · rintro ⟨i,hi⟩
    exact head_mem (mem_incoming.mp hi)

theorem weight_all [Fintype ι] (E : Edges ι) : weight E = ∑ j, fee (incoming E j).card := by
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
  have he := Finset.not_nonempty_iff_eq_empty.mp (mt head_iff.mpr hj)
  simp [he,fee]

theorem weight_le (E : Edges ι) : weight E + (heads E).card ≤ E.card := by
  have hd : E.card = ∑ j ∈ heads E, (incoming E j).card := by
    simp only [incoming_card]
    exact Finset.card_eq_sum_card_fiberwise (f := Prod.snd) fun _ h => head_mem h
  rw [weight,hd]
  have he : (heads E).card = ∑ _j ∈ heads E, (1:ℕ) := by simp
  rw [he,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  have hn := Finset.card_pos.mpr (head_iff.mp hj)
  unfold fee
  omega

theorem drop_sub (E : Edges ι) (j : ι) : dropHead E j ⊆ E := Finset.filter_subset _ _

theorem drop_incoming {i : ι} (h : i ≠ j) : incoming (dropHead E j) i = incoming E i := by
  ext k
  simp [dropHead,h]

theorem drop_heads (E : Edges ι) (j : ι) : heads (dropHead E j) = (heads E).erase j := by
  ext i
  by_cases he : i = j
  · subst i
    simp [head_iff,Finset.Nonempty,dropHead]
  · rw [Finset.mem_erase,and_iff_right he,head_iff,head_iff,drop_incoming he]

theorem weight_drop (h : j ∈ heads E) :
    weight (dropHead E j) + fee (incoming E j).card = weight E := by
  unfold weight
  rw [drop_heads,← Finset.sum_erase_add _ (fun i => fee (incoming E i).card) h]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [drop_incoming (Finset.mem_erase.mp hi).1]

variable [Fintype ι] {x : Table ι}

omit [LinearOrder ι] in
theorem rows_mono {F : Edges ι} (h : F ⊆ E) : rows x F ⊆ rows x E :=
  image_mono h

theorem drop_zero (h : Contact x E) (hj : ∀ e ∈ E, e.2 ≤ j)
    {u : Table ι} (hu : u ∈ Submodule.span ℝ (rows x (dropHead E j))) : u j = 0 := by
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨⟨a,b⟩,he,rfl⟩ := hv
    obtain ⟨he,hb⟩ := Finset.mem_filter.mp he
    have hab : a < b := h.time _ he
    rw [edge_eval _ hab.ne,ite_eq_right (hab.trans_le (hj _ he)).ne',ite_eq_right hb.symm]
  | zero => rfl
  | add _ _ _ _ ih ih' => rw [Pi.add_apply,ih,ih',zero_add]
  | smul _ _ _ ih => rw [Pi.smul_apply,ih,smul_zero]

end RsaFormal.ForceFront.DiskDecision
