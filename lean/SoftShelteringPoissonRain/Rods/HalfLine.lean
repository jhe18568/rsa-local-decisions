import SoftShelteringPoissonRain.Rods.HalfSymmetry

/-! # The true half-line survival law, including the empty raw strip -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real


open SoftSheltering.Extensions
variable {X : Sky} {s t b : ℝ}

def startsAt (s : ℝ) : Sky := {p | s ≤ coord p}

theorem starts_zero : startsAt 0 = leftSideᶜ := by ext; simp [startsAt,leftSide]

/-- Clearing a long half-line window forces an empty strip of original
proposals. Only proposals carrying the unit auxiliary marks are rods. -/
theorem half_strip (h : Good X) (hc : clean 0 X) (hs : 0 ≤ s) :
    voidIn 0 (1+s) (X ∩ startsAt 0) ↔
      (∀ p ∈ X, p.1 ∈ lane → 0 ≤ coord p → s ≤ coord p) ∧
      voidIn 0 (1+s) (X ∩ startsAt s) := by
  have hu : ∀ hg : (∀ p ∈ X, p.1 ∈ lane → 0 ≤ coord p → s ≤ coord p),
      accepted (X ∩ startsAt 0) = accepted (X ∩ startsAt s) := by
    intro hg
    have he : X ∩ startsAt 0 ∩ space lane = X ∩ startsAt s ∩ space lane :=
      Subset.antisymm (fun p hp => ⟨⟨hp.1.1,hg p hp.1.1 hp.2 hp.1.2⟩,hp.2⟩)
        (fun _ hp => ⟨⟨hp.1.1,hs.trans hp.1.2⟩,hp.2⟩)
    have hl : line (X ∩ startsAt 0) = line (X ∩ startsAt s) := congrArg (image pin) he
    ext p
    exact ⟨fun hp => ⟨(he.subset ⟨hp.1,hp.2.1⟩).1,hp.2.1,hl ▸ hp.2.2⟩,
      fun hp => ⟨(he.symm.subset ⟨hp.1,hp.2.1⟩).1,hp.2.1,hl.symm ▸ hp.2.2⟩⟩
  constructor
  · intro hv
    have hg : ∀ p ∈ X, p.1 ∈ lane → 0 ≤ coord p → s ≤ coord p := by
      intro p hp hd hx
      by_contra! hn
      have hm : ∀ q ∈ accepted (X ∩ startsAt 0), 1+s ≤ coord q := by
        intro q hq
        exact le_of_not_gt fun he => hv q hq ⟨lt_of_le_of_ne hq.1.2
          (hc q hq.1.1).2.2.1.symm,he⟩
      have hw : p ∈ accepted (X ∩ startsAt 0) := by
        refine ⟨⟨hp,hx⟩,(rule (h.sub inter_subset_left) ⟨hp,hx⟩ hd).mpr ?_⟩
        intro q hq _
        rw [abs_sub_comm]
        exact le_trans (by linarith [hm q hq]) (le_abs_self _)
      linarith [hm p hw]
    exact ⟨hg,by unfold voidIn at *; rwa [← hu hg]⟩
  · rintro ⟨hg,hv⟩
    unfold voidIn at *
    rwa [hu hg]

def halfClosed (b t : ℝ) := {ω | ∀ p ∈ accepted (past t (raw ω ∩ startsAt 0)),
  coord p ∉ Icc 0 b}

theorem closed_half (b t : ℝ) :
    halfClosed b t =ᵐ[storm] {ω | halfSilent false b t (raw ω)} := by
  filter_upwards [clean_ae 0,clean_ae b] with ω h₁ h₂
  rw [halfClosed,mem_ofPred_eq,starts_zero]
  apply propext
  change _ ↔ ∀ p ∈ accepted (past t (raw ω ∩ leftSideᶜ)), coord p ∉ Ioo 0 b
  apply forall_congr'
  intro p
  refine forall_congr' fun hp => not_congr ?_
  have ha := (h₁ p hp.1.1.1).2.2.1
  have hb := (h₂ p hp.1.1.1).2.2.1
  exact ⟨fun h => ⟨h.1.lt_of_ne ha.symm,h.2.lt_of_ne hb⟩,fun h => ⟨h.1.le,h.2.le⟩⟩

theorem half_mass (b t) : storm.real (halfClosed b t) = half b t :=
  measureReal_congr (closed_half b t)

end RsaFormal.ForceFront.Rods
