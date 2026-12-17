import SoftShelteringPoissonRain.Fluctuation.Intensity.Moments

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Real

theorem chord (z : Point) {r : ℝ} (hr : 0 ≤ r) (a b : ℝ) :
    euclid (Round.orbit z r a) (Round.orbit z r b) ≤ r*|a-b| := by
  rw [← sq_le_sq₀ (euclid_nn _ _) (by positivity),Round.law_cos,mul_pow,sq_abs]
  have he : cos (a-b) = 1 - 2*sin ((a-b)/2)^2 := by
    have h := Real.cos_two_mul ((a-b)/2)
    rw [mul_div_cancel₀ _ (by norm_num)] at h
    linarith only [h,Real.sin_sq_add_cos_sq ((a-b)/2)]
  rw [he]
  have hs : sin ((a-b)/2)^2 ≤ ((a-b)/2)^2 := sq_le_sq.mpr Real.abs_sin_le_abs
  linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg r)]

theorem diagonal_length {x y : Point} {l : ℝ} (h : dist x y ≤ l) :
    euclid x y ≤ sqrt 2*l := by
  have hl := dist_nonneg.trans h
  rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq] at h
  rw [← sq_le_sq₀ (euclid_nn _ _) (by positivity),euclid_sq,mul_pow,sq_sqrt (by norm_num)]
  linarith only [sq_le_sq.mpr (h.1.trans (le_abs_self l)),sq_le_sq.mpr (h.2.trans (le_abs_self l))]

theorem centres_close (c : Point) {p q : Pose} {l u : ℝ}
    (hl : dist p.2 q.2 ≤ l) (hu : |p.1-q.1| ≤ u) :
    euclid ((poseMotion p).apply c) ((poseMotion q).apply c) ≤ sqrt 2*l + euclid c 0*u := by
  let y : Pose := (p.1,q.2)
  refine (euclid_tri _ ((poseMotion y).apply c) _).trans (add_le_add ?_ ?_)
  · have he : euclid ((poseMotion p).apply c) ((poseMotion y).apply c) = euclid p.2 q.2 := by
      rw [← sq_eq_sq₀ (euclid_nn _ _) (euclid_nn _ _),euclid_sq,euclid_sq]
      simp only [poseMotion,RigidMotion2D.apply,y]; ring
    exact he.trans_le (diagonal_length hl)
  · obtain ⟨b,hb⟩ := Round.orbit_exists 0 c
    conv_lhs => rw [hb]
    rw [show poseMotion y = RigidMotion2D.mk p.1 q.2 from rfl,
      show poseMotion q = RigidMotion2D.mk q.1 q.2 from rfl,Round.orbit_move,Round.orbit_move]
    refine (chord _ (euclid_nn _ _) _ _).trans ?_
    rw [add_sub_add_right_eq_sub]
    exact mul_le_mul_of_nonneg_left hu (euclid_nn _ _)

theorem meet_mid {x y : Point} {r : ℝ} (h : euclid x y < 2*r) :
    ∃ z, euclid z x < r ∧ euclid z y < r := by
  let z : Point := ((x.1+y.1)/2,(x.2+y.2)/2)
  have hx : euclid z x = euclid x y/2 := by
    rw [← sq_eq_sq₀ (euclid_nn _ _) (div_nonneg (euclid_nn _ _) (by norm_num : (0:ℝ) ≤ 2)),
      euclid_sq,div_pow,euclid_sq]; unfold z; dsimp; ring
  have hy : euclid z y = euclid x y/2 := by
    rw [← sq_eq_sq₀ (euclid_nn _ _) (div_nonneg (euclid_nn _ _) (by norm_num : (0:ℝ) ≤ 2)),
      euclid_sq,div_pow,euclid_sq]; unfold z; dsimp; ring
  exact ⟨z,by linarith only [hx,h],by linarith only [hy,h]⟩

theorem sufficient_cell {S : Scene} {c : Point} {ρ l u : ℝ} {D : Set Pose}
    (hi : ∀ x, euclid x c < ρ → x ∈ interior S.K)
    (hs : sqrt 2*l + euclid c 0*u < 2*ρ)
    (hw : ∀ p ∈ D, ∀ q ∈ D, dist p.2 q.2 ≤ l ∧ |p.1-q.1| ≤ u) : Clique S D := by
  intro p hp q hq
  obtain ⟨hl,hu⟩ := hw p hp q hq
  obtain ⟨z,h₁,h₂⟩ := meet_mid ((centres_close (p := p) (q := q) c hl hu).trans_lt hs)
  have h (p : Pose) (he : euclid z ((poseMotion p).apply c) < ρ) : z ∈ S.material p := by
    apply (S.material_iff p z).mpr
    apply hi
    rwa [← euclid_rigid (poseMotion p),RigidMotion2D.apply_apply_inv]
  exact not_disjoint_iff.mpr ⟨z,h p h₁,h q h₂⟩

end RsaFormal.ForceFront.Fluctuation
