import SoftShelteringPoissonRain.DiskDecision.NormalDerivative

/-! # The exact squared-distance-three boundary in the separated single-star test -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {p q a b z c : Point}

theorem midpoint_sq (hz : euclid p z = 1) (hc : Opp c q z) (hu : euclid q c = 1) :
    euclid p c ^ 2 = (euclid p q ^ 2 - 1) / 2 := by
  have he := blend_sq q z p (1/2)
  rw [hc.mid,euclid_sym c p,euclid_sym q p,euclid_sym z p,hz,
    hc.distance ((euclid_sym _ _).trans hu)] at he
  linarith only [he]

/-- Strict exclusion applies below the boundary. On the boundary a
third distinct common point would be required. -/
theorem boundary_split (hn : a ≠ b)
    (ha : euclid p a = 1) (hb : euclid p b = 1)
    (ha' : euclid q a = 1) (hb' : euclid q b = 1) (hs : 1 ≤ euclid b a)
    (hz : euclid p z = 1) (hc : Opp c q z) (hu : euclid q c = 1) :
    euclid p q ^ 2 < 3 ∧ euclid p c < 1 ∨
      euclid p q ^ 2 = 3 ∧ euclid p c = 1 ∧ (c = a ∨ c = b) := by
  have he := midpoint_sq hz hc hu
  rcases (circle_distance ha hb ha' hb' hs).lt_or_eq with hd|hd
  · exact .inl ⟨hd,by nlinarith⟩
  have hf : euclid p c = 1 := by nlinarith [euclid_nn p c]
  have hpq : p ≠ q := by rintro rfl; rw [zero_dist] at hd; norm_num at hd
  exact .inr ⟨hd,hf,(no_three hpq (hf.trans ha.symm) (hf.trans hb.symm)
    (hu.trans ha'.symm) (hu.trans hb'.symm)).imp_right (fun h => h.resolve_right hn)⟩

theorem boundary_example :
    ∃ p q a b z : Point, a ≠ b ∧ euclid p a = 1 ∧ euclid p b = 1 ∧
      euclid q a = 1 ∧ euclid q b = 1 ∧ euclid b a = 1 ∧ euclid p z = 1 ∧
      Opp a q z ∧ euclid p q ^ 2 = 3 := by
  let p : Point := (0,0)
  let q : Point := (√3,0)
  let a : Point := (√3/2,1/2)
  let b : Point := (√3/2,-1/2)
  let z : Point := (0,1)
  refine ⟨p,q,a,b,z,by norm_num [a,b],?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← sq_eq_sq₀ (euclid_nn _ _) zero_le_one,euclid_sq]
    dsimp [p,a]; nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  · rw [← sq_eq_sq₀ (euclid_nn _ _) zero_le_one,euclid_sq]
    dsimp [p,b]; nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  · rw [← sq_eq_sq₀ (euclid_nn _ _) zero_le_one,euclid_sq]
    dsimp [q,a]; nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  · rw [← sq_eq_sq₀ (euclid_nn _ _) zero_le_one,euclid_sq]
    dsimp [q,b]; nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  · rw [← sq_eq_sq₀ (euclid_nn _ _) zero_le_one,euclid_sq]
    norm_num [a,b]
  · rw [← sq_eq_sq₀ (euclid_nn _ _) zero_le_one,euclid_sq]
    norm_num [p,z]
  · unfold Opp
    ext <;> simp [a,q,z] <;> ring
  · rw [euclid_sq]
    simp [p,q]

end RsaFormal.ForceFront.DiskDecision
