import SoftShelteringPoissonRain.DiskDecision.Greedy

/-! # Simultaneous local estimates for all independent selections of labels -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

open scoped Topology
variable {ι α β : Type} [Fintype ι] [Fintype α]

def costs (w : α → ℝ) := ∏ i, ENNReal.ofReal (w i)

def fitsBox (f : α → Table ι → ℝ) (c w : α → ℝ) (y : Table ι) :=
  ∀ i, |f i y - c i| ≤ w i

theorem box_volume (c w : α → ℝ) :
    volume (univ.pi fun i => Icc (c i-w i) (c i+w i)) = 2^Fintype.card α * costs w := by
  rw [volume_pi_pi]
  have he (i) : volume (Icc (c i-w i) (c i+w i)) = 2*ENNReal.ofReal (w i) := by
    rw [Real.volume_Icc,show c i+w i-(c i-w i) = 2*w i by ring,ENNReal.ofReal_mul
      (by norm_num),ENNReal.ofReal_ofNat]
  simp only [he,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,costs]

theorem chart_box {f : α → Table ι → ℝ} {x : Table ι}
    (hd : ∀ i, ContDiffAt ℝ 1 (f i) x) (hi : LinearIndependent ℝ (fun i => grad (f i) x)) :
    ∃ s ∈ 𝓝 x, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (c w : α → ℝ) (A : Set (Table ι)), A ⊆ s →
      (∀ y ∈ A, fitsBox f c w y) → volume A ≤ C * costs w := by
  let D := fun i => fderiv ℝ (f i) x
  have he : LinearIndependent ℝ D := LinearIndependent.of_comp toRow hi
  have hs : HasStrictFDerivAt (fun y i => f i y) (ContinuousLinearMap.pi D) x :=
    hasStrictFDerivAt_pi.mpr fun i => (hd i).hasStrictFDerivAt one_ne_zero
  obtain ⟨s,hs,C,hC,hb⟩ := submersion_volume volume volume hs (covectors_onto he)
  refine ⟨s,hs,C*2^Fintype.card α,ENNReal.mul_ne_top hC (by finiteness),?_⟩
  intro c w A ha hf
  rw [mul_assoc,← box_volume c]
  apply hb A ha
  intro y hy i _
  have he := abs_le.mp (hf y hy i)
  exact ⟨by dsimp; linarith,by dsimp; linarith⟩

theorem chart_selected {f : α → Table ι → ℝ} {g : β → Table ι → ℝ} {x : Table ι}
    (hf : ∀ i, ContDiffAt ℝ 1 (f i) x) (hg : ∀ i, ContDiffAt ℝ 1 (g i) x) (B : Finset β)
    (hi : enoughRows (fun i => grad (f i) x) (fun i => grad (g i) x) B) :
    ∃ s ∈ 𝓝 x, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (c w : α → ℝ) (d v : β → ℝ) (A : Set (Table ι)), A ⊆ s →
      (∀ y ∈ A, fitsBox f c w y ∧ fitsBox g d v y) →
      volume A ≤ C * costs w * ∏ i ∈ B, ENNReal.ofReal (v i) := by
  have hd : ∀ i, ContDiffAt ℝ 1 (joinedRows f g B i) x := by
    rintro (i|i)
    · exact hf i
    · exact hg i.val
  have hh : LinearIndependent ℝ (fun i => grad (joinedRows f g B i) x) := by
    have he : (fun i => grad (joinedRows f g B i) x) =
        joinedRows (fun i => grad (f i) x) (fun i => grad (g i) x) B := by
      funext i; cases i <;> rfl
    rw [he]
    exact hi.independent
  obtain ⟨s,hs,C,hC,h⟩ := chart_box hd hh
  refine ⟨s,hs,C,hC,fun c w d v A ha he => ?_⟩
  have hl := h (joinedRows c d B) (joinedRows w v B) A ha (by
    rintro y hy (i|i)
    · exact (he y hy).1 i
    · exact (he y hy).2 i.val)
  rw [costs,Fintype.prod_sum_type] at hl
  change volume A ≤ C * (costs w * ∏ i : ↥B, ENNReal.ofReal (v i.val)) at hl
  rw [Finset.prod_coe_sort B (fun i => ENNReal.ofReal (v i)),← mul_assoc] at hl
  exact hl

variable [Fintype β]

theorem all_selections {f : α → Table ι → ℝ} {g : β → Table ι → ℝ} {x : Table ι}
    (hf : ∀ i, ContDiffAt ℝ 1 (f i) x) (hg : ∀ i, ContDiffAt ℝ 1 (g i) x) :
    ∃ s ∈ 𝓝 x, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ B : Finset β,
      enoughRows (fun i => grad (f i) x) (fun i => grad (g i) x) B →
      ∀ (c w : α → ℝ) (d v : β → ℝ) (A : Set (Table ι)), A ⊆ s →
      (∀ y ∈ A, fitsBox f c w y ∧ fitsBox g d v y) →
      volume A ≤ C * costs w * ∏ i ∈ B, ENNReal.ofReal (v i) := by
  let T := {B : Finset β // enoughRows (fun i => grad (f i) x) (fun i => grad (g i) x) B}
  have hi := fun B : T => chart_selected hf hg B.val B.property
  choose s hs C hc h using hi
  refine ⟨⋂ i, s i,iInter_mem.mpr hs,∑ i, C i,ENNReal.sum_ne_top.mpr (fun i _ => hc i),?_⟩
  intro B hb c w d v A ha he
  let i : T := ⟨B,hb⟩
  refine (h i c w d v A (ha.trans (iInter_subset _ i)) he).trans ?_
  exact mul_le_mul_left (mul_le_mul_left (Finset.single_le_sum
    (f := C) (fun _ _ => bot_le) (Finset.mem_univ i)) _) _

end RsaFormal.ForceFront.DiskDecision
