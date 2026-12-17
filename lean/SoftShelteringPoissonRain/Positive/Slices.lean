import SoftShelteringPoissonRain.Positive.Outcome
import SoftShelteringPoissonRain.Saturation.Translate

/-! # Repartitioning an infinite rain without ordering infinitely many points -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

structure Slices where
  cell : ℕ → Sky
  meas : ∀ i, MeasurableSet (cell i)
  apart : ∀ ⦃i j⦄, i ≠ j → cell i ⊆ (cell j)ᶜ
  covers : ∀ p, ∃ i, p ∈ cell i

namespace Slices

def shells : Slices :=
  ⟨shell,shell_meas,fun _ _ h => shell_sep h,fun _ => ⟨_,rfl⟩⟩

def row (F : Slices) (a : Rain) : Sample := fun i => keep (F.cell i) a

theorem row_meas (F : Slices) : Measurable F.row :=
  Measurable.of_eval fun i => keep_meas (F.meas i)

def rainOn (F : Slices) (μ : Measure Atom) [∀ i, IsFiniteMeasure (μ.restrict (F.cell i))] :=
  Measure.infinitePi (fun i => process (μ.restrict (F.cell i)))

theorem row_law (F : Slices) (μ : Measure Atom) [IsFiniteMeasure μ] :
    MeasurePreserving F.row (process μ) (F.rainOn μ) := by
  refine ⟨F.row_meas,Measure.eq_infinitePi _ ?_⟩
  intro s t ht
  rw [Measure.map_apply F.row_meas (MeasurableSet.pi s.countable_toSet (fun i _ => ht i))]
  induction s using Finset.induction_on generalizing μ with
  | empty => simp
  | @insert i s hi ih =>
    have hs (j) (hj : j ∈ s) : F.cell j ⊆ (F.cell i)ᶜ :=
      F.apart (by rintro rfl; exact hi hj)
    have he : F.row ⁻¹' (↑(insert i s) : Set ℕ).pi t =
        split (F.cell i) ⁻¹' (t i ×ˢ (F.row ⁻¹' (s : Set ℕ).pi t)) := by
      ext a
      change (∀ j ∈ (↑(insert i s) : Set ℕ), F.row a j ∈ t j) ↔
        keep (F.cell i) a ∈ t i ∧ ∀ j ∈ (s : Set ℕ), F.row (keep (F.cell i)ᶜ a) j ∈ t j
      have hk (j) (hj : j ∈ s) : F.row (keep (F.cell i)ᶜ a) j = F.row a j := by
        rw [row,keep_keep,inter_eq_self_of_subset_right (hs _ hj)]
        rfl
      simp only [Finset.mem_coe,Finset.mem_insert]
      exact ⟨fun h => ⟨h i (.inl rfl),fun j hj => (hk j hj).symm ▸ h j (.inr hj)⟩,
        fun h j hj => hj.elim (by rintro rfl; exact h.1) (fun e => hk j e ▸ h.2 j e)⟩
    rw [he,(split_law μ (F.meas i)).measure_preimage
      ((ht i).prod ((MeasurableSet.pi s.countable_toSet (fun j _ => ht j)).preimage
        F.row_meas)).nullMeasurableSet,Measure.prod_prod,ih,Finset.prod_insert hi]
    refine congrArg (process (μ.restrict (F.cell i)) (t i) * ·) (Finset.prod_congr rfl fun j hj => ?_)
    simp only [Measure.restrict_restrict_of_subset (hs j hj)]

variable (F G : Slices) (μ : Measure Atom) [∀ i, IsFiniteMeasure (μ.restrict (F.cell i))]

def refineBy (e : ℕ × ℕ ≃ ℕ) (ω : Sample) : Sample :=
  fun k => G.row (ω (e.symm k).1) (e.symm k).2

theorem raw_refine (e : ℕ × ℕ ≃ ℕ) (ω) : raw (G.refineBy e ω) = raw ω := by
  ext p
  simp only [raw,refineBy,row,pts_keep,mem_iUnion,mem_inter_iff]
  constructor
  · rintro ⟨k,h,_⟩; exact ⟨_,h⟩
  · rintro ⟨i,hi⟩
    obtain ⟨j,hj⟩ := G.covers p
    exact ⟨e (i,j),by simpa using And.intro hi hj⟩

theorem refined (e : ℕ × ℕ ≃ ℕ) :
    MeasurePreserving (G.refineBy e) (F.rainOn μ)
      (Measure.infinitePi fun k => process ((μ.restrict (F.cell (e.symm k).1)).restrict
        (G.cell (e.symm k).2))) := by
  let ν := fun i j => process ((μ.restrict (F.cell i)).restrict (G.cell j))
  have h₁ : MeasurePreserving (fun ω : Sample => fun i => G.row (ω i)) (F.rainOn μ)
      (Measure.infinitePi fun i => Measure.infinitePi (ν i)) := by
    refine ⟨Measurable.of_eval fun i => G.row_meas.comp (measurable_pi_apply i),?_⟩
    unfold rainOn
    rw [Measure.infinitePi_map_pi _ (f := fun _ => G.row) (fun _ => G.row_meas)]
    exact congrArg Measure.infinitePi (funext fun i => (G.row_law _).map_eq)
  have h₂ : MeasurePreserving (MeasurableEquiv.curry ℕ ℕ Rain).symm
      (Measure.infinitePi fun i => Measure.infinitePi (ν i))
      (Measure.infinitePi fun p : ℕ × ℕ => ν p.1 p.2) :=
    ⟨(MeasurableEquiv.curry _ _ _).symm.measurable,Measure.infinitePi_map_curry_symm ν⟩
  have h₃ : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => Rain) e)
      (Measure.infinitePi fun p : ℕ × ℕ => ν p.1 p.2)
      (Measure.infinitePi fun k => ν (e.symm k).1 (e.symm k).2) := by
    refine ⟨(MeasurableEquiv.piCongrLeft _ _).measurable,?_⟩
    simpa only [Equiv.symm_apply_apply] using Measure.infinitePi_map_piCongrLeft
      (fun k => ν (e.symm k).1 (e.symm k).2) e
  have he := h₃.comp (h₂.comp h₁)
  have eq : (MeasurableEquiv.piCongrLeft (fun _ => Rain) e) ∘
      ((MeasurableEquiv.curry ℕ ℕ Rain).symm ∘ fun ω : Sample => fun i => G.row (ω i)) =
      G.refineBy e := by
    funext ω i
    simp only [Function.comp_apply,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply,
      eq_rec_constant]
    rfl
  rw [eq] at he
  exact he

end Slices

end RsaFormal.ForceFront.Positive
