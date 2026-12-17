import SoftShelteringPoissonRain.DiskDecision.StarHub

/-! # Compress straight pairs and exclude the remaining extremal stars -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {ι : Type} {H : Finset ι} {x : ι → Point} {R : ι → ι → Prop}
  {a b c i j k : ι}

namespace StarNet

structure Link (x : ι → Point) (H : Finset ι) (i a j : ι) : Prop where
  head : j ∈ H
  pos : 0 < euclid (x i) (x j)
  along : x j - x i = euclid (x i) (x j) • (x a - x i)

theorem Link.ne (h : Link x H i a j) : i ≠ j := by
  rintro rfl
  exact h.pos.ne' (zero_dist _)

theorem Link.separate (g : StarNet x H R)
    (h : Link x H i a j) (h' : Link x H i b k) (hab : a ≠ b) : j ≠ k := by
  rintro rfl
  have he := h.along.symm.trans h'.along
  exact hab (g.inj (sub_left_inj.mp (smul_right_injective _ h.pos.ne' he)))

theorem link (g : StarNet x H R) (ha : R i a) : ∃ j, Link x H i a j ∧ ∃ b, R j b := by
  by_cases h : a ∈ H
  · exact ⟨a,⟨h,by rw [g.unit ha]; norm_num,by rw [g.unit ha,one_smul]⟩,i,g.symm ha⟩
  obtain ⟨j,hj,he⟩ := g.exterior_pair h (g.symm ha)
  have hd := he.distance (g.unit (g.symm ha))
  refine ⟨j,⟨g.outer hj h,by rw [hd]; norm_num,?_⟩,a,g.symm hj⟩
  rw [hd,← sub_add_sub_cancel (x j) (x a) (x i),show x j-x a = _ from he,two_smul]
  abel

theorem inner_pair (g : StarNet x H R) (hi : i ∈ H) (ha : R i a) :
    ∃ b, R i b ∧ Opp (x i) (x a) (x b) := by
  rcases g.balance ha with h|⟨b,c,hb,hc,hab,hac,hbc⟩
  · exact h
  obtain ⟨j,hj,hj'⟩ := g.link ha
  obtain ⟨k,hk,_⟩ := g.link hb
  obtain ⟨l,hl,_⟩ := g.link hc
  rcases cover_three g.card hi hj.head hk.head hj.ne hk.ne
    (Link.separate g hj hk hab) hl.head with h|h|h
  · exact (hl.ne h.symm).elim
  · exact (Link.separate g hj hl hac h.symm).elim
  · exact (Link.separate g hk hl hbc h.symm).elim

theorem Link.straight (h : Link x H i a j) (h' : Link x H i b k)
    (hu : euclid (x i) (x a) = 1) (hb : Opp (x i) (x a) (x b)) :
    euclid (x j) (x k) = euclid (x i) (x j) + euclid (x i) (x k) := by
  have he : x j - x k = (euclid (x i) (x j)+euclid (x i) (x k)) • (x a - x i) := by
    rw [← sub_sub_sub_cancel_right (x j) (x k) (x i),h.along,h'.along,
      show x b-x i = _ from hb,smul_neg,sub_neg_eq_add,add_smul]
  rw [← len_sub,he,len_smul,len_sub,euclid_sym (x a) (x i),hu,mul_one,
    abs_of_pos (add_pos h.pos h'.pos)]

theorem middle (g : StarNet x H R) (hi : i ∈ H) (ha : R i a) :
    ∃ j ∈ H, ∃ k ∈ H, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ (∃ b, R j b) ∧
      euclid (x i) (x j) < euclid (x j) (x k) ∧
      euclid (x i) (x k) < euclid (x j) (x k) := by
  obtain ⟨b,hb,he⟩ := g.inner_pair hi ha
  have hab : a ≠ b := by
    have h := he.distance (g.unit ha)
    rintro rfl; simp at h
  obtain ⟨j,hj,hj'⟩ := g.link ha
  obtain ⟨k,hk,_⟩ := g.link hb
  have hL := hj.straight hk (g.unit ha) he
  refine ⟨j,hj.head,k,hk.head,hj.ne,hk.ne,Link.separate g hj hk hab,hj',
    by linarith [hk.pos],by linarith [hj.pos]⟩

theorem absurd_at (g : StarNet x H R) (hi : i ∈ H) (ha : R i a) : False := by
  obtain ⟨j,hj,k,hk,hij,hik,hjk,⟨b,hb⟩,_,h₃⟩ := g.middle hi ha
  obtain ⟨l,hl,m,hm,hjl,hjm,hlm,_,h₁,h₂⟩ := g.middle hj hb
  have he := cover_three g.card hi hj hk hij hik hjk hl
  have hf := cover_three g.card hi hj hk hij hik hjk hm
  rcases he with e|e|e <;> rcases hf with f|f|f <;> subst l <;> subst m <;>
    first | contradiction | linarith [euclid_sym (x k) (x i)]

theorem impossible (g : StarNet x H R) (ha : R i a) : False :=
  (g.cover ha).elim (fun hi => g.absurd_at hi ha) (fun hi => g.absurd_at hi (g.symm ha))

end StarNet

end RsaFormal.ForceFront.DiskDecision
