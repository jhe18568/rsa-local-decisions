import SoftShelteringPoissonRain.Pocket.Axes

/-! # The center and radius block and three independent angular columns -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

def centerMatrix (a : Box) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i => ![cos (alpha a i),sin (alpha a i),1]

theorem axes_radial (a : Box) (v : Axes) (i) :
    (inAxes a v).1.1 i =
      cos (alpha a i) * v.1.1 0 + sin (alpha a i) * v.1.1 1 + v.1.1 2 := by
  change (alignedDerivative a (packInput v) (inner i)).1 = _
  rw [aligned_inner]
  rfl

theorem axes_tangent (a : Box) (v : Axes) (i) :
    (inAxes a v).1.2 i =
      -sin (alpha a i) * v.1.1 0 + cos (alpha a i) * v.1.1 1 + (1+gap a) * v.1.2 i := by
  change (alignedDerivative a (packInput v) (inner i)).2 = _
  rw [aligned_inner,input_offset]
  rfl

theorem outer_zero (a : Box) (v : Guards) : (inAxes a (0,v)).1 = 0 := by
  apply Prod.ext
  · funext i; simp [axes_radial]
  · funext i; simp [axes_tangent]

theorem angles_zero (a : Box) (v : Triple) : (leftBlock (inAxes a) (0,v)).1 = 0 := by
  funext i
  change (inAxes a ((0,v),0)).1.1 i = 0
  simp [axes_radial]

theorem center_block (a : Box) :
    leftBlock (leftBlock (inAxes a)) = Matrix.toLin' (centerMatrix a) := by
  apply LinearMap.ext
  intro v
  funext i
  change (inAxes a ((v,0),0)).1.1 i = _
  simp [axes_radial,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,centerMatrix,Fin.sum_univ_three]

theorem angle_block (a : Box) :
    rightBlock (leftBlock (inAxes a)) = (1+gap a) • LinearMap.id := by
  apply LinearMap.ext
  intro v
  funext i
  change (inAxes a ((0,v),0)).1.2 i = (1+gap a) * v i
  simp [axes_tangent]

theorem inner_det (a : Box) :
    (leftBlock (inAxes a)).det = (centerMatrix a).det * (1+gap a)^3 := by
  rw [split_det _ (angles_zero a),center_block,angle_block,LinearMap.det_toLin',
    LinearMap.det_smul,LinearMap.det_id,mul_one]
  simp [Triple]

end RsaFormal.ForceFront.Pocket
