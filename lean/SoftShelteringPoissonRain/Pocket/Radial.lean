import SoftShelteringPoissonRain.Pocket.Velocity

/-! # Resolve the six velocities in orthonormal radial and tangential coordinates -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

def radial (θ : ℝ) : Point →ₗ[ℝ] Point where
  toFun p := (cos θ*p.1 + sin θ*p.2,-sin θ*p.1 + cos θ*p.2)
  map_add' := by intro p q; ext <;> simp <;> ring
  map_smul' := by intro r p; ext <;> simp <;> ring

theorem radial_det (θ : ℝ) : (radial θ).det = 1 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply,Module.Basis.finTwoProd_zero,Module.Basis.finTwoProd_one]
  simp [radial]
  nlinarith [sin_sq_add_cos_sq θ]

theorem rotated_velocity (d : Point) (r dr θ dθ : ℝ) :
    radial θ (velocity d r dr θ dθ) =
      (cos θ*d.1 + sin θ*d.2 + dr,-sin θ*d.1 + cos θ*d.2 + r*dθ) := by
  ext <;> simp [radial,velocity]
  · linear_combination dr * sin_sq_add_cos_sq θ
  · linear_combination r*dθ * sin_sq_add_cos_sq θ

def angles (a : Box) := Fin.append (alpha a) (guardAngle a)

def resolve (a : Box) : Box →ₗ[ℝ] Box :=
  LinearMap.pi fun i => (radial (angles a i)).comp (LinearMap.proj i)

theorem resolve_det (a : Box) : (resolve a).det = 1 := by
  rw [resolve,LinearMap.det_pi (fun i => radial (angles a i))]
  simp [radial_det]

def alignedDerivative (a : Box) : Box →ₗ[ℝ] Box :=
  (resolve a).comp (fderiv ℝ layout a).toLinearMap

theorem aligned_det (a : Box) :
    (alignedDerivative a).det = (fderiv ℝ layout a).det := by
  rw [alignedDerivative,LinearMap.det_comp,resolve_det,one_mul]

theorem aligned_inner (a d : Box) (i) :
    alignedDerivative a d (inner i) =
      (cos (alpha a i)*(origin d).1 + sin (alpha a i)*(origin d).2 + gap d,
       -sin (alpha a i)*(origin d).1 + cos (alpha a i)*(origin d).2 +
         (1+gap a)*offset d i) := by
  change radial (angles a (inner i)) (fderiv ℝ layout a d (inner i)) = _
  rw [show angles a (inner i) = alpha a i from Fin.append_left _ _ i,
    inner_derivative,rotated_velocity]

theorem aligned_guard (a d : Box) (i) :
    alignedDerivative a d (outer i) =
      (cos (guardAngle a i)*(origin d).1 + sin (guardAngle a i)*(origin d).2 + (d (outer i)).1,
       -sin (guardAngle a i)*(origin d).1 + cos (guardAngle a i)*(origin d).2 +
         guardRad a i * (d (outer i)).2) := by
  change radial (angles a (outer i)) (fderiv ℝ layout a d (outer i)) = _
  rw [show angles a (outer i) = guardAngle a i from Fin.append_right _ _ i,
    guard_derivative,rotated_velocity]

end RsaFormal.ForceFront.Pocket
