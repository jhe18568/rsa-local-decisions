import SoftShelteringPoissonRain.Pocket.Recover

/-! # Differentiating the twelve actual Cartesian coordinates of the layout -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

theorem layout_differentiable : Differentiable ℝ layout := by
  apply differentiable_pi.mpr
  intro j
  rcases six j with ⟨i,rfl⟩|⟨i,rfl⟩
  · have ho : Differentiable ℝ (fun a => offset a i) := by
      fin_cases i <;> simp [offset] <;> fun_prop
    simp only [xi,alpha,orbit,origin,gap]
    fun_prop
  · simp only [yi,guardRad,guardAngle,origin,orbit]
    fun_prop

def velocity (d : Point) (r dr θ dθ : ℝ) : Point :=
  (d.1 + (dr*cos θ + r*(-sin θ*dθ)),d.2 + (dr*sin θ + r*(cos θ*dθ)))

theorem orbit_derivative (o d : Point) (r dr θ dθ : ℝ) :
    HasDerivAt (fun t : ℝ => orbit (o + t • d) (r+t*dr) (θ+t*dθ))
      (velocity d r dr θ dθ) 0 := by
  have hl (x y : ℝ) : HasDerivAt (fun t : ℝ => x+t*y) y 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const y).const_add x
  have hx := (hl o.1 d.1).add ((hl r dr).mul (hl θ dθ).cos)
  have hy := (hl o.2 d.2).add ((hl r dr).mul (hl θ dθ).sin)
  simp only [zero_mul,add_zero] at hx hy
  exact hx.prodMk hy

theorem layout_directional (a d : Box) (i : Fin 6) :
    HasDerivAt (fun t : ℝ => layout (a + t • d) i) (fderiv ℝ layout a d i) 0 := by
  have hh : HasDerivAt (fun t : ℝ => a + t • d) d 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add a
  have h := (layout_differentiable (a + (0:ℝ) • d)).hasFDerivAt.comp_hasDerivAt 0 hh
  simp only [zero_smul,add_zero] at h
  exact hasDerivAt_pi.mp h i

theorem offset_direction (a d : Box) (t : ℝ) (i : Fin 3) :
    offset (a + t • d) i = offset a i + t * offset d i := by
  fin_cases i <;> rfl

theorem inner_derivative (a d : Box) (i) :
    fderiv ℝ layout a d (inner i) =
      velocity (origin d) (1+gap a) (gap d) (alpha a i) (offset d i) := by
  have h := layout_directional a d (inner i)
  have hg (t : ℝ) : 1+gap (a + t • d) = 1+gap a + t*gap d := (add_assoc _ _ _).symm
  have ha (t : ℝ) : alpha (a + t • d) i = alpha a i + t*offset d i := by
    rw [alpha,offset_direction,← add_assoc]
    rfl
  simp only [xi,hg,ha] at h
  exact h.unique (orbit_derivative (origin a) _ _ _ _ _)

theorem guard_derivative (a d : Box) (i) :
    fderiv ℝ layout a d (outer i) =
      velocity (origin d) (guardRad a i) (d (outer i)).1 (guardAngle a i) (d (outer i)).2 := by
  have h := layout_directional a d (outer i)
  have hr (t : ℝ) : guardRad (a + t • d) i = guardRad a i + t*(d (outer i)).1 :=
    (add_assoc _ _ _).symm
  have ha (t : ℝ) : guardAngle (a + t • d) i = guardAngle a i + t*(d (outer i)).2 :=
    (add_assoc _ _ _).symm
  simp only [yi,hr,ha] at h
  exact h.unique (orbit_derivative (origin a) _ _ _ _ _)

end RsaFormal.ForceFront.Pocket
