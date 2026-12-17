import SoftShelteringPoissonRain.Fluctuation.LocalPrice.Stop

/-! # Certification by finite unions of tested interior boxes -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Grid TopologicalSpace

namespace LocalPrice

variable {E : Type} {A : Set E} {B : ℕ → Set E}

def inside (B : ℕ → Set E) (A : Set E) (k : ℕ) :=
  ⋃ j ∈ (Finset.range k).filter (fun i => B i ⊆ A), B j

theorem inside_sub (B : ℕ → Set E) (A k) : inside B A k ⊆ A :=
  iUnion₂_subset fun _ h => (Finset.mem_filter.mp h).2

theorem increases (B : ℕ → Set E) (A) : Monotone (inside B A) :=
  fun _ _ hij => iUnion₂_mono' fun j hj =>
    ⟨j,Finset.filter_subset_filter _ (Finset.range_mono hij) hj,Subset.rfl⟩

variable [TopologicalSpace E]

theorem inside_union (hb : IsTopologicalBasis (range B)) (A) :
    (⋃ k, inside B A k) = interior A := by
  apply Subset.antisymm
  · refine iUnion_subset fun k => interior_maximal (inside_sub _ _ _) ?_
    exact isOpen_biUnion fun i _ => hb.isOpen ⟨i,rfl⟩
  · intro x hx
    obtain ⟨_,⟨i,rfl⟩,hi,h⟩ := hb.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    exact mem_iUnion.mpr ⟨i+1,mem_iUnion₂.mpr ⟨i,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),h⟩,hi⟩⟩

theorem inner_limit [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    (hb : IsTopologicalBasis (range B)) (he : μ (frontier A) = 0) :
    Tendsto (fun k => μ.real (inside B A k)) atTop (nhds (μ.real A)) := by
  have h : interior A =ᵐ[μ] A := by
    rw [ae_eq_set,sdiff_eq_empty.mpr interior_subset,measure_empty]
    exact ⟨rfl,measure_mono_null (sdiff_subset_sdiff subset_closure Subset.rfl) he⟩
  have ht := tendsto_measure_iUnion_atTop (μ := μ) (increases B A)
  rw [inside_union hb,measure_congr h] at ht
  exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp ht

def quote (S : Scene) (d : ℝ) (b : ∀ n, ℕ → Set (RowT n)) (t n k : ℕ) :=
  Real.exp (-(9*d^2*t)) * ((iidArray (slab d t) n).real
    (inside (b n) (closed S d t n) k) / (n.factorial:ℝ))

variable {S : Scene} {d : ℝ} {b : ∀ n, ℕ → Set (RowT n)}

theorem by_boxes (hb : ∀ n, IsTopologicalBasis (range (b n)))
    (he : ∀ t n : ℕ, iidArray (slab d t) n (frontier (closed S d t n)) = 0) :
    certified S d (quote S d b) := by
  intro t n
  refine ⟨fun k => ?_,((inner_limit (hb n) (he t n)).div_const _).const_mul _⟩
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (measureReal_mono (inside_sub _ _ _)) (Nat.cast_nonneg _)) (Real.exp_pos _).le

end LocalPrice

end RsaFormal.ForceFront.Fluctuation
