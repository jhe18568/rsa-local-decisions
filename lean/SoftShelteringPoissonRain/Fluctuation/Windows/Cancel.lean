import SoftShelteringPoissonRain.Fluctuation.Windows.Parity

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Probe

variable {S : Scene} (a b : Probe S)

def separated (s : Bool) := {i | i ∈ signs s ∧ a.apart b i}

def close (s : Bool) := {i | i ∈ signs s ∧ ¬a.apart b i}

def leftOver (s : Bool) := (storm.prod storm).real (group (a.copies b) (a.close b s))

theorem leftOver_eq (s) : a.leftOver b s =
    (∑' i : a.close b s, storm (a.bin i.val.1)*storm (b.bin i.val.2)).toReal := by
  rw [leftOver,measureReal_def,mass_group (a.copies_meas b) (a.copies_unique b)]
  simp only [copies,Measure.prod_prod]

theorem group_split {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : Pair → Set α} (hm : ∀ i, MeasurableSet (f i))
    (hu : ∀ᵐ ω ∂μ, ∀ i j, ω ∈ f i → ω ∈ f j → i = j) (s) :
    μ.real (group f (signs s)) = μ.real (group f (a.separated b s)) +
      μ.real (group f (a.close b s)) := by
  have he : group f (signs s) = group f (a.separated b s) ∪ group f (a.close b s) := by
    ext ω
    simp only [group,mem_union,mem_iUnion]
    constructor
    · rintro ⟨i,h⟩
      by_cases hi : a.apart b i
      · exact .inl ⟨⟨i, i.property,hi⟩, h⟩
      · exact .inr ⟨⟨i, i.property,hi⟩, h⟩
    · rintro (⟨i,h⟩|⟨i,h⟩) <;> exact ⟨⟨i,i.property.1⟩,h⟩
  rw [he]
  refine measureReal_union₀ (MeasurableSet.iUnion fun i : a.close b s => hm i.val).nullMeasurableSet ?_
  suffices ∀ᵐ ω ∂μ, ¬ω ∈ group f (a.separated b s) ∩ group f (a.close b s) by
    simpa only [not_not,ofPred_mem_eq,AEDisjoint] using ae_iff.mp this
  filter_upwards [hu] with ω h h'
  obtain ⟨i,hi⟩ := mem_iUnion.mp h'.1
  obtain ⟨j,hj⟩ := mem_iUnion.mp h'.2
  exact j.property.2 ((h _ _ hi hj) ▸ i.property.2)

theorem accounting (s) :
    storm.real (group (a.joint b) (a.close b s)) = a.leftOver b s + delta s (cov a.event b.event) := by
  have hp := a.group_split b (a.joint_meas b) (a.joint_unique b) s
  have hq := a.group_split b (a.copies_meas b) (a.copies_unique b) s
  rw [full_joint,cancel _ _ (fun _ h => h.2)] at hp
  rw [full_copies] at hq
  unfold leftOver
  linarith only [hp,hq]

theorem unseparated (s) : a.leftOver b s =
    matchMass s (storm.real a.event) (storm.real b.event) -
      (storm.prod storm).real (group (a.copies b) (a.separated b s)) := by
  rw [← full_copies,a.group_split b (a.copies_meas b) (a.copies_unique b)]
  unfold leftOver; ring


theorem eq71 : cov a.event b.event ∈ Icc (-(a.leftOver b true)/2) (a.leftOver b false/2) := by
  have h (s) := (measureReal_nonneg.trans_eq (a.accounting b s))
  have h₁ := h true
  have h₂ := h false
  simp only [delta,Bool.false_eq_true,ite_false,ite_true] at h₁ h₂
  constructor <;> linarith

end Probe

end RsaFormal.ForceFront.Fluctuation
