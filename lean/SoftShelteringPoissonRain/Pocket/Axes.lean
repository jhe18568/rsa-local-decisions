import SoftShelteringPoissonRain.Pocket.Blocks

/-! # Accounting for the input and output permutations of all twelve coordinates -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

abbrev Triple := Fin 3 → ℝ
abbrev Guards := Fin 3 → Point
abbrev Axes := (Triple × Triple) × Guards

/-- Reorder inner output pairs as three radial and three angular
components. Keep the three outer pairs together. -/
def regroup : Box ≃ₗ[ℝ] Axes where
  toFun x := ((fun i => (x (inner i)).1,fun i => (x (inner i)).2),fun i => x (outer i))
  invFun v := Fin.append (fun i => (v.1.1 i,v.1.2 i)) v.2
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
  left_inv := by
    intro x
    funext j
    fin_cases j <;> rfl
  right_inv := by
    intro v
    apply Prod.ext
    · apply Prod.ext <;> funext i <;> simp only [inner,Fin.append_left]
    · funext i; fin_cases i <;> rfl

/-- Supply the center, aperture, three inner angles and three pairs
of outer coordinates in the order used by layout. -/
def packInput : Axes →ₗ[ℝ] Box where
  toFun v := Fin.append ![(v.1.1 0,v.1.1 1),(v.1.1 2,v.1.2 0),(v.1.2 1,v.1.2 2)] v.2
  map_add' := by intro x y; funext j; fin_cases j <;> rfl
  map_smul' := by intro r x; funext j; fin_cases j <;> rfl

theorem input_offset (v : Axes) (i) : offset (packInput v) i = v.1.2 i := by
  fin_cases i <;> rfl

theorem input_outer (v : Axes) (i) : packInput v (outer i) = v.2 i :=
  Fin.append_right _ _ _

def reorder : Axes →ₗ[ℝ] Axes := regroup.toLinearMap ∘ₗ packInput

theorem reorder_four : reorder ∘ₗ reorder ∘ₗ reorder ∘ₗ reorder = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  · funext i
    change packInput (reorder (reorder (reorder x))) (outer i) = x.2 i
    have h (v : Axes) : (reorder v).2 i = v.2 i := input_outer _ _
    rw [input_outer,h,h,h]

theorem reorder_det : |reorder.det| = 1 := by
  have he := congrArg LinearMap.det reorder_four
  simp only [LinearMap.det_comp,LinearMap.det_id] at he
  have hh : reorder.det^2 = 1 := by nlinarith [sq_nonneg reorder.det]
  rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one,sq_abs,hh,one_pow]

def inAxes (a : Box) : Axes →ₗ[ℝ] Axes :=
  regroup.toLinearMap ∘ₗ alignedDerivative a ∘ₗ packInput

theorem inAxes_det (a : Box) :
    |(inAxes a).det| = |(fderiv ℝ layout a).det| := by
  have he : inAxes a =
      (regroup.toLinearMap ∘ₗ alignedDerivative a ∘ₗ regroup.symm.toLinearMap) ∘ₗ reorder := by
    apply LinearMap.ext
    intro v
    simp [inAxes,reorder]
  rw [he,LinearMap.det_comp,LinearMap.det_conj,abs_mul,reorder_det,mul_one,aligned_det]

end RsaFormal.ForceFront.Pocket
