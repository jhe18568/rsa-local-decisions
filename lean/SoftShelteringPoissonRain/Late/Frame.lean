import SoftShelteringPoissonRain.Late.LocalCut

/-! # Euclidean inner and outer disks at an arbitrary material reference point -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Late
open Window Midpoint

open Local SoftSheltering

/-- Euclidean distance. The metric instance on ℝ × ℝ is the sup metric. -/
def euclid (x y : Point) := dist (⟨x.1,x.2⟩ : ℂ) (⟨y.1,y.2⟩ : ℂ)

theorem euclid_sq (x y : Point) :
    euclid x y ^ 2 = (x.1-y.1)^2 + (x.2-y.2)^2 := by
  rw [euclid,dist_eq_norm,Complex.sq_norm,Complex.normSq_apply]
  simp [pow_two]

theorem euclid_nn (x y : Point) : 0 ≤ euclid x y := dist_nonneg

theorem euclid_sym (x y : Point) : euclid x y = euclid y x := dist_comm _ _

theorem euclid_tri (x y z : Point) : euclid x z ≤ euclid x y + euclid y z :=
  dist_triangle _ _ _

theorem sup_le_euclid (x y : Point) : dist x y ≤ euclid x y := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,euclid,dist_eq_norm]
  let z : ℂ := (⟨x.1,x.2⟩ : ℂ) - ⟨y.1,y.2⟩
  exact max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)

theorem euclid_cont (y : Point) : Continuous (fun x => euclid x y) := by
  have he (x) : euclid x y = Real.sqrt ((x.1-y.1)^2 + (x.2-y.2)^2) := by
    rw [← euclid_sq, Real.sqrt_sq (euclid_nn _ _)]
  simp_rw [he]
  fun_prop

theorem euclid_rigid (g : RigidMotion2D) (x y : Point) :
    euclid (g.apply x) (g.apply y) = euclid x y := by
  rw [← sq_eq_sq₀ (euclid_nn _ _) (euclid_nn _ _),euclid_sq,euclid_sq]
  simp only [RigidMotion2D.apply]
  linear_combination ((x.1-y.1)^2 + (x.2-y.2)^2) * Real.sin_sq_add_cos_sq g.θ

/-- Three lengths and a material point. Fits records the geometric input. -/
structure Frame where
  c : Point
  ρ : ℝ
  R : ℝ
  ℓ : ℝ

namespace Frame

structure Fits (F : Frame) (K : Set Point) : Prop where
  inner : ∀ x, euclid x F.c < F.ρ → x ∈ interior K
  outer : ∀ x ∈ K, euclid x F.c ≤ F.R
  radius : 0 < F.ρ
  bound : 0 ≤ F.R
  step : 0 < F.ℓ
  small : F.ℓ < Real.sqrt 2 * F.ρ

/-- No smoothness, convexity, centering convention or uniform-in-shape
inradius is required. We can fix the frame before choosing the domain. -/
theorem exists_fit {K : Set Point} (hK : IsCompact K) (hi : (interior K).Nonempty) :
    ∃ F : Frame, F.Fits K := by
  obtain ⟨c,hc⟩ := hi
  obtain ⟨ρ,hρ,hb⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
  obtain ⟨z,_,hz⟩ := hK.exists_isMaxOn ⟨c,interior_subset hc⟩ (euclid_cont c).continuousOn
  refine ⟨⟨c,ρ,euclid z c,ρ⟩,?_,fun _ hx => hz hx,hρ,euclid_nn _ _,hρ,?_⟩
  · exact fun x hx => hb (Metric.mem_ball.mpr ((sup_le_euclid x c).trans_lt hx))
  · have h₂ : 1 < Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
    exact lt_mul_of_one_lt_left hρ h₂

variable {F : Frame} {S : Scene}

def center (F : Frame) (p : Pose) := (poseMotion p).apply F.c

theorem center_cont (F : Frame) : Continuous F.center := by
  unfold center poseMotion RigidMotion2D.apply
  fun_prop

theorem inside_material (hf : F.Fits S.K) {p : Pose} {z : Point}
    (hz : euclid z (F.center p) < F.ρ) : z ∈ S.material p := by
  apply (S.material_iff p z).mpr
  apply hf.inner
  rwa [← euclid_rigid (poseMotion p),RigidMotion2D.apply_apply_inv]

theorem near (hf : F.Fits S.K) {p : Pose} {z : Point}
    (hz : z ∈ (poseMotion p).apply '' S.K) : euclid z (F.center p) ≤ F.R := by
  obtain ⟨x,hx,rfl⟩ := hz
  rw [center,euclid_rigid]
  exact hf.outer x hx

theorem centers_close (hf : F.Fits S.K) {p q : Pose} (h : S.collide p q) :
    euclid (F.center p) (F.center q) ≤ 2*F.R := by
  obtain ⟨z,hp,hq⟩ := not_disjoint_iff.mp h
  refine (euclid_tri _ z _).trans ?_
  rw [euclid_sym _ z,two_mul]
  exact add_le_add (near hf (image_mono interior_subset hp)) (near hf (image_mono interior_subset hq))

def d (F : Frame) := 2*F.R + Real.sqrt 2*F.ℓ

theorem d_pos {K : Set Point} (hf : F.Fits K) : 0 < F.d :=
  add_pos_of_nonneg_of_pos (by have := hf.bound; positivity)
    (mul_pos (by positivity) hf.step)

end Frame
end RsaFormal.ForceFront.Late
