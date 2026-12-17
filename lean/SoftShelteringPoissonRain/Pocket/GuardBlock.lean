import SoftShelteringPoissonRain.Pocket.Angular

/-! # The three polar determinants of the guards in the full differential -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

def stretch (b : ℝ) : Point →ₗ[ℝ] Point where
  toFun p := (p.1,b * p.2)
  map_add' := by intro p q; simp [mul_add]
  map_smul' := by intro r p; simp [mul_left_comm]

theorem stretch_det (b : ℝ) : (stretch b).det = b := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply,Module.Basis.finTwoProd_zero,Module.Basis.finTwoProd_one]
  simp [stretch]

theorem guard_block (a : Box) :
    rightBlock (inAxes a) =
      LinearMap.pi (fun i => (stretch (guardRad a i)).comp (LinearMap.proj i)) := by
  apply LinearMap.ext
  intro v
  funext i
  change alignedDerivative a (packInput (0,v)) (outer i) = stretch (guardRad a i) (v i)
  rw [aligned_guard,input_outer,show origin (packInput (0,v)) = 0 by rfl]
  simp [stretch]

theorem guards_det (a : Box) : (rightBlock (inAxes a)).det = ∏ i, guardRad a i := by
  rw [guard_block,LinearMap.det_pi (fun i => stretch (guardRad a i))]
  simp [stretch_det]

theorem aligned_jacobian (a : Box) :
    |(fderiv ℝ layout a).det| =
      |(1+gap a)^3 * (∏ i, guardRad a i) * (centerMatrix a).det| := by
  rw [← inAxes_det,split_det _ (outer_zero a),guards_det,inner_det]
  congr 1
  ring

end RsaFormal.ForceFront.Pocket
