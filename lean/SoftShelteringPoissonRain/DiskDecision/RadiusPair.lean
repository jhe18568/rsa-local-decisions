import SoftShelteringPoissonRain.DiskDecision.Transmit

/-! # The shared-diameter and two-common-anchor alternatives for separated peaks -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {ι : Type} {x : Table ι} {p q : Point} {w v : ι → ℝ} {i j k a b : ι}

def Spaced (x : Table ι) := ∀ i j, i ≠ j → 1 ≤ euclid (x i) (x j)

theorem Spaced.injective (h : Spaced x) : Function.Injective x := by
  intro i j he
  by_contra hn
  have hh := h i j hn
  rw [he,zero_dist] at hh
  norm_num at hh

theorem Opp.twice {a b : Point} (h : Opp p a b) : (2:ℝ) • p = a+b := by
  have he := congrArg Prod.fst h
  have hf := congrArg Prod.snd h
  ext <;> simp at he hf ⊢ <;> linarith

theorem Opp.mid {a b : Point} (h : Opp p a b) : blend a b (1/2) = p := by
  apply smul_right_injective _ (by norm_num : (2:ℝ) ≠ 0)
  change (2:ℝ) • blend a b (1/2) = (2:ℝ) • p
  rw [h.twice]
  ext <;> simp [blend] <;> ring

theorem Forced.diameter (h : Forced x p j i) (ha : Opp p (x a) (x i)) :
    (∃ t : ℝ, 0 < t ∧ x j - x a = t • (p-x a)) := by
  rcases h with rfl|h
  · refine ⟨2,by norm_num,?_⟩
    rw [← sub_add_sub_cancel (x i) p (x a),show x i-p = _ from ha,neg_sub,two_smul]
  · refine ⟨3,by norm_num,?_⟩
    have h₁ := ha.twice
    have h₂ := h.twice
    have he : x j - x a = (3:ℝ) • (p-x a) := by
      rw [show x j = (2:ℝ) • x i - p by rw [h₂,add_sub_cancel_left],
        show x i = (2:ℝ) • p - x a by rw [h₁,add_sub_cancel_left]]
      ext <;> simp <;> ring
    exact he

theorem both_diameters (ha : Opp p (x a) (x i)) (hb : Opp q (x a) (x k))
    (hp : euclid p (x a) = 1) (hq : euclid q (x a) = 1)
    (hi : Forced x p j i) (hk : Forced x q j k) : p = q := by
  obtain ⟨s,hs,he⟩ := hi.diameter ha
  obtain ⟨t,ht,hf⟩ := hk.diameter hb
  have hh := congrArg len (he.symm.trans hf)
  rw [len_smul,len_smul,abs_of_pos hs,abs_of_pos ht,len_sub,len_sub,hp,hq,mul_one,mul_one] at hh
  subst t
  exact sub_left_inj.mp (smul_right_injective _ hs.ne' (he.symm.trans hf))

theorem direct_midpoint (hh : euclid p q^2 ≤ 3) (hk : 1 ≤ euclid p (x k))
    (hn : euclid p (x k) ≠ 1) (hi : euclid p (x j) = 1)
    (h : Opp (x k) q (x j)) (hu : euclid q (x k) = 1) : False := by
  have he := blend_sq q (x j) p (1/2)
  rw [h.mid,euclid_sym (x k) p,euclid_sym q p,euclid_sym (x j) p,hi,
    h.distance ((euclid_sym _ _).trans hu)] at he
  nlinarith [lt_of_le_of_ne hk hn.symm]

theorem both_midpoints (hh : euclid p q^2 ≤ 3) (hk : 1 ≤ euclid (x i) (x k))
    (hi : Opp (x i) p (x j)) (hu : Opp (x k) q (x j)) : False := by
  have he : (2:ℝ) • (x i-x k) = p-q := by rw [smul_sub,hi.twice,hu.twice,add_sub_add_right_eq_sub]
  have hm := congrArg len he
  rw [len_smul,abs_of_pos (by norm_num : (0:ℝ) < 2),len_sub,len_sub] at hm
  nlinarith

theorem forced_separated (hs : Spaced x) (hh : euclid p q^2 ≤ 3) (hik : i ≠ k)
    (hi : euclid p (x i) = 1) (hk : euclid q (x k) = 1)
    (h₁ : 1 ≤ euclid p (x k)) (h₂ : 1 ≤ euclid q (x i))
    (h₃ : euclid p (x k) ≠ 1) (h₄ : euclid q (x i) ≠ 1)
    (hf : Forced x p j i) (hg : Forced x q j k) : False := by
  rcases hf with hf|hf <;> rcases hg with hg|hg
  · exact hik (hf.trans hg.symm)
  · subst i
    exact direct_midpoint hh h₁ h₃ hi hg hk
  · subst k
    exact direct_midpoint (by rw [euclid_sym]; exact hh) h₂ h₄ hk hf hi
  · exact both_midpoints hh (hs _ _ hik) hf hg

variable [Fintype ι]

theorem Radial.diameter (h : Radial x p w) (hx : Function.Injective x)
    (hi : w i ≠ 0) (ha : w a ≠ 0) (hn : a ≠ i)
    (ht : ∀ k, w k ≠ 0 → k = a ∨ k = i) : Opp p (x a) (x i) := by
  have he := h.zero_sum
  rw [two_terms hn (fun k h₁ h₂ => by
    rw [radiusRow,show w k = 0 from by_contra fun h => (ht k h).elim h₁ h₂,zero_smul])] at he
  exact unit_collinear (h.unit _ ha) (h.unit _ hi) (hx.ne hn) (two_forces ha he)

end RsaFormal.ForceFront.DiskDecision
