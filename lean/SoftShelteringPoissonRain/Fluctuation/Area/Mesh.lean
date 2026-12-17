import SoftShelteringPoissonRain.Fluctuation.Area.Near

/-! # Weighted finite meshes and point-specific error intervals -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

structure Mesh (B : Set Point) where
  ι : Type
  fin : Fintype ι
  tile : ι → Set Point
  tag : ι → Point
  meas : ∀ i, MeasurableSet (tile i)
  total : (⋃ i, tile i) = B
  apart : Pairwise (Function.onFun Disjoint tile)

attribute [instance] Mesh.fin

variable {B : Set Point} {S : Scene} {T : ℝ≥0∞} {w : Point → ℝ} {u b ε δ : ℝ}

namespace Mesh

variable (P : Mesh B)

def fine (u : ℝ) := ∀ i, ∀ x ∈ P.tile i, euclid x (P.tag i) ≤ u

def wt (w : Point → ℝ) (i : P.ι) := ∫ x in P.tile i, w x

def quad (w : Point → ℝ) (f : P.ι → ℝ) := ∑ i, f i * P.wt w i

theorem sub (i) : P.tile i ⊆ B := (subset_iUnion P.tile i).trans P.total.subset

theorem tile_int (hB : volume B ≠ ∞) (hw : Weight w) (i) :
    IntegrableOn w (P.tile i) := (hw.local_int hB).mono_set (P.sub i)

theorem wt_nonneg (hw : Weight w) (i) : 0 ≤ P.wt w i := integral_nonneg fun x => (hw.unit x).1

theorem wt_sum (hB : volume B ≠ ∞) (hw : Weight w) :
    ∑ i, P.wt w i = ∫ x in B, w x := by
  have h := integral_iUnion_fintype P.meas P.apart (P.tile_int hB hw)
  rw [P.total] at h
  exact h.symm

theorem cell_bound (hB : volume B ≠ ∞) (hw : Weight w) (i)
    {f e : ℝ} (he : ∀ x ∈ P.tile i, |f-kernel S T x| ≤ e) :
    |f * P.wt w i - ∫ x in P.tile i, kernel S T x * w x| ≤ e*P.wt w i := by
  have hi := P.tile_int hB hw i
  have hj := (hw.int S T).integrableOn (s := P.tile i)
  rw [wt,← integral_const_mul,← integral_const_mul,← integral_sub (hi.const_mul _) hj]
  refine abs_integral_le_integral_abs.trans (setIntegral_mono_on ((hi.const_mul _).sub hj).abs
    (hi.const_mul _) (P.meas i) ?_)
  intro x hx
  simp only [← sub_mul,abs_mul,abs_of_nonneg (hw.unit x).1]
  exact mul_le_mul_of_nonneg_right (he x hx) (hw.unit x).1

theorem local_cost (hB : volume B ≠ ∞) (hw : Weight w)
    {f e : P.ι → ℝ} (he : ∀ i, ∀ x ∈ P.tile i, |f i - kernel S T x| ≤ e i) :
    |P.quad w f - ∫ x in B, kernel S T x*w x| ≤ P.quad w e := by
  unfold quad
  have h := integral_iUnion_fintype P.meas P.apart (fun _ => (hw.int S T).integrableOn)
  rw [P.total] at h
  rw [h,← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    P.cell_bound hB hw i (he i))

theorem sampled (hB : volume B ≠ ∞) (hw : Weight w)
    {f : P.ι → ℝ} (he : ∀ i, |f i-kernel S T (P.tag i)| ≤ ε)
    (hd : ∀ i, ∀ x ∈ P.tile i, |kernel S T (P.tag i)-kernel S T x| ≤ δ) :
    |P.quad w f - ∫ x in B, kernel S T x*w x| ≤ (ε+δ)*(∫ x in B, w x) := by
  refine (P.local_cost hB hw (e := fun _ => ε+δ)
    (fun i x hx => (abs_sub_le _ _ _).trans (add_le_add (he i) (hd i x hx)))).trans_eq ?_
  rw [quad,← Finset.mul_sum,P.wt_sum hB hw]

end Mesh

end RsaFormal.ForceFront.Fluctuation
