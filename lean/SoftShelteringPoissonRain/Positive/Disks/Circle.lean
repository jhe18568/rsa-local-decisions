import SoftShelteringPoissonRain.Positive.Disks.PositivePair

/-! # For two compatible disks it suffices to check the entire target circle -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Round
open Real Disk

/-- Given a point missed strictly by both closed disks, move along a
perpendicular bisector direction in which neither distance decreases. -/
theorem push_out {x y q z : Point} (hxy : 1 ≤ euclid x y) (hq : euclid q z ≤ 1/2)
    (ha : 1 < euclid q x) (hb : 1 < euclid q y) :
    ∃ w, euclid w z = 1/2 ∧ 1 < euclid w x ∧ 1 < euclid w y := by
  let v : Point := (x.2-y.2,y.1-x.1)
  let dot := fun a : Point => (q.1-a.1)*v.1 + (q.2-a.2)*v.2
  have he : dot x = dot y := by unfold dot v; dsimp; ring
  obtain ⟨b,hb',hx,hy⟩ : ∃ b : ℝ, b^2 = 1 ∧ 0 ≤ b * dot x ∧ 0 ≤ b * dot y := by
    rw [he]
    rcases le_total 0 (dot y) with h|h
    · exact ⟨1,by norm_num,by simpa,by simpa⟩
    · exact ⟨-1,by norm_num,by simpa,by simpa⟩
  let f := fun t : ℝ => q + (t*b) • v
  have hf : Continuous f := by unfold f; fun_prop
  have hd (t) (a) :
      euclid (f t) a ^ 2 = euclid q a ^ 2 + 2*t*(b*dot a) + t^2*euclid x y ^ 2 := by
    rw [euclid_sq,euclid_sq,euclid_sq]
    simp only [f,dot,v,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination t^2*((x.1-y.1)^2+(x.2-y.2)^2) * hb'
  have fe : f 0 = q := by simp [f]
  have h₂ : 1/2 ≤ euclid (f 2) z := by
    have h₀ := hd 2 q
    simp only [dot,sub_self,zero_mul,add_zero,mul_zero] at h₀
    have hl : 2 ≤ euclid (f 2) q := by
      nlinarith [euclid_nn (f 2) q,sq_nonneg (euclid q q)]
    have hu := euclid_tri (f 2) z q
    rw [euclid_sym z q] at hu
    linarith
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 2 by norm_num)
    ((euclid_cont z).comp hf).continuousOn
    (show (1/2:ℝ) ∈ Icc (euclid (f 0) z) (euclid (f 2) z) from ⟨fe.symm ▸ hq,h₂⟩)
  have hl (a : Point) (hd' : 0 ≤ b * dot a) : euclid q a ≤ euclid (f t) a := by
    rw [← sq_le_sq₀ (euclid_nn _ _) (euclid_nn _ _),hd]
    have := ht.1
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  exact ⟨f t,ht',ha.trans_le (hl _ hx),hb.trans_le (hl _ hy)⟩

theorem circle_test {S : Scene} (h : S.K = K) {z : Point} {a : vector 2}
    (hc : Zone.compatiblePoses S a) :
    poseMeasure (residue S (ball z (1/2)) a) = 0 ↔
      ∀ w, euclid w z = 1/2 → euclid w (a 0).2 ≤ 1 ∨ euclid w (a 1).2 ≤ 1 := by
  constructor
  · intro hz w hw
    by_contra! hn
    exact (uncovered h hw.le (Fin.forall_fin_two.mpr hn)).ne' hz
  · intro hf
    have ht : poseMeasure ({p : Pose | euclid p.2 (a 0).2 = 1} ∪
        {p : Pose | euclid p.2 (a 1).2 = 1}) = 0 := measure_union_null (tangent_null _ _) (tangent_null _ _)
    refine measure_mono_null ?_ ht
    intro p hp
    have hh (i) : 1 ≤ euclid p.2 (a i).2 :=
      le_of_not_gt fun h' => hp.2 i ((collision h _ _).mpr h')
    by_contra h'
    have hs : 1 ≤ euclid (a 0).2 (a 1).2 :=
      le_of_not_gt fun e => hc 0 1 (by decide) ((collision h _ _).mpr e)
    obtain ⟨w,hw,h₁,h₂⟩ := push_out hs hp.1.2.le
      (lt_of_le_of_ne (hh 0) (fun e => h' (.inl e.symm)))
      (lt_of_le_of_ne (hh 1) (fun e => h' (.inr e.symm)))
    exact (hf _ hw).elim h₁.not_ge h₂.not_ge

end Round

end RsaFormal.ForceFront.Positive
