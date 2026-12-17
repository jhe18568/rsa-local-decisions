import SoftShelteringPoissonRain.Positive.Slices

/-! # Transport of unlabelled locally finite Poisson rain under an intensity map -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Slices
variable (F G : Slices) (μ : Measure Atom)
  [∀ i, IsFiniteMeasure (μ.restrict (F.cell i))] [∀ i, IsFiniteMeasure (μ.restrict (G.cell i))]

theorem same {P : Sky → Prop} (hp : Measurable (fun ω => P (raw ω))) :
    F.rainOn μ {ω | P (raw ω)} = G.rainOn μ {ω | P (raw ω)} := by
  let e := Nat.pairEquiv
  let f := (Equiv.prodComm ℕ ℕ).trans e
  have h₁ := (F.refined G μ e).measure_preimage hp.setOf.nullMeasurableSet
  have h₂ := (G.refined F μ f).measure_preimage hp.setOf.nullMeasurableSet
  simp only [preimage_ofPred_eq,raw_refine] at h₁ h₂
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  apply congrArg (fun m : Measure Sample => m {ω | P (raw ω)})
  apply congrArg Measure.infinitePi
  funext k
  have he : (μ.restrict (F.cell (e.symm k).1)).restrict (G.cell (e.symm k).2) =
      (μ.restrict (G.cell (f.symm k).1)).restrict (F.cell (f.symm k).2) := by
    rw [Measure.restrict_restrict (G.meas _),Measure.restrict_restrict (F.meas _),inter_comm]
    rfl
  simp only [he]

def pull {g : Atom → Atom} (h : Measurable g) : Slices where
  cell i := g ⁻¹' shell i
  meas i := (shell_meas i).preimage h
  apart _ _ h _ hp := shell_sep h hp
  covers _ := ⟨_,rfl⟩

end Slices

def transform (g : Atom → Atom) (ω : Sample) : Sample := fun k => applyRow g (ω k)

theorem transform_meas {g} (hg : Measurable g) : Measurable (transform g) :=
  Measurable.of_eval fun i => (applyRow_meas hg).comp (measurable_pi_apply i)

theorem raw_transform (g) (ω) : raw (transform g ω) = g '' raw ω := by
  ext p
  simp only [raw,transform,mem_iUnion,pts,applyRow,mem_image,mem_range,Function.comp_apply]
  exact ⟨fun ⟨i,j,h⟩ => ⟨_,⟨i,j,rfl⟩,h⟩,by rintro ⟨_,⟨i,j,rfl⟩,h⟩; exact ⟨i,j,h⟩⟩

theorem transport {μ ν : Measure Atom} [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    {g : Atom → Atom} (hg : MeasurePreserving g μ ν)
    {P : Sky → Prop} (hp : Measurable (fun ω => P (raw ω))) :
    spray μ {ω | P (g '' raw ω)} = spray ν {ω | P (raw ω)} := by
  let G := Slices.pull hg.measurable
  have hG : ∀ i, IsFiniteMeasure (μ.restrict (G.cell i)) := by
    intro i
    exact isFiniteMeasure_restrict.mpr
      ((hg.measure_preimage (shell_meas i).nullMeasurableSet).trans_ne (shell_bounded i).measure_lt_top.ne)
  have hF : ∀ i, IsFiniteMeasure (μ.restrict (Slices.shells.cell i)) := part_finite μ
  have he : MeasurePreserving (transform g) (G.rainOn μ) (spray ν) := by
    refine ⟨transform_meas hg.measurable,?_⟩
    unfold Slices.rainOn spray transform
    rw [Measure.infinitePi_map_pi _ (f := fun _ => applyRow g) (fun _ => applyRow_meas hg.measurable)]
    refine congrArg Measure.infinitePi (funext fun i => ?_)
    have h' : MeasurePreserving g (μ.restrict (G.cell i)) (part ν i) :=
      hg.restrict_preimage (shell_meas i)
    exact (map_process h').map_eq
  have hpm : Measurable (fun ω => P (g '' raw ω)) := by
    simpa only [Function.comp_def,raw_transform] using hp.comp (transform_meas hg.measurable)
  refine (Slices.same (P := fun X => P (g '' X)) Slices.shells G μ hpm).trans ?_
  rw [← he.measure_preimage hp.setOf.nullMeasurableSet]
  simp only [preimage_ofPred_eq,raw_transform]

end RsaFormal.ForceFront.Positive
