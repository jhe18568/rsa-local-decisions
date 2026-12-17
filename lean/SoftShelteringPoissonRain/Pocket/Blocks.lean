import SoftShelteringPoissonRain.Pocket.Radial

/-! # Lower triangular determinants for pairs of real vector spaces -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {M N : Type} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
  [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N]

def leftBlock (F : M × N →ₗ[ℝ] M × N) : M →ₗ[ℝ] M :=
  LinearMap.fst ℝ M N ∘ₗ F ∘ₗ LinearMap.inl ℝ M N

def rightBlock (F : M × N →ₗ[ℝ] M × N) : N →ₗ[ℝ] N :=
  LinearMap.snd ℝ M N ∘ₗ F ∘ₗ LinearMap.inr ℝ M N

theorem split_det (F : M × N →ₗ[ℝ] M × N) (hz : ∀ y, (F (0,y)).1 = 0) :
    F.det = (leftBlock F).det * (rightBlock F).det := by
  let a := Module.Free.chooseBasis ℝ M
  let b := Module.Free.chooseBasis ℝ N
  let C := LinearMap.snd ℝ M N ∘ₗ F ∘ₗ LinearMap.inl ℝ M N
  have he : LinearMap.toMatrix (a.prod b) (a.prod b) F =
      Matrix.fromBlocks (LinearMap.toMatrix a a (leftBlock F)) 0
        (LinearMap.toMatrix a b C) (LinearMap.toMatrix b b (rightBlock F)) := by
    ext (i|i) (j|j) <;> simp [LinearMap.toMatrix_apply,Module.Basis.prod_apply,
      leftBlock,rightBlock,C,hz]
  rw [← LinearMap.det_toMatrix (a.prod b),he,Matrix.det_fromBlocks_zero₁₂,
    LinearMap.det_toMatrix,LinearMap.det_toMatrix]

end RsaFormal.ForceFront.Pocket
