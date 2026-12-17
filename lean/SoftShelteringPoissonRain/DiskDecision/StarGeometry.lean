import SoftShelteringPoissonRain.DiskDecision.Widths

/-! # Unit chords, diameters and a three-vertex cover -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {p q a b : Point}

/-- This excludes an equilateral unit triangle on the unit circle.
Both square roots are eliminated by the common chord identities. -/
theorem no_unit_four (hpq : euclid p q = 1) (hab : euclid a b = 1)
    (hpa : euclid p a = 1) (hpb : euclid p b = 1)
    (hqa : euclid q a = 1) (hqb : euclid q b = 1) : False := by
  have hp := hpa.trans hpb.symm
  have hq := hqa.trans hqb.symm
  have ha : a ≠ b := by rintro rfl; simp at hab
  have he := chord_sum hp hq ha
  have hd := chord_difference hp hq
  have hn := chord_norm hp
  rw [hpq,hpa,hqa,sub_self,abs_zero,mul_zero,mul_one,abs_eq_zero] at he
  rw [euclid_sym b a,hab,hpq,mul_one] at hd
  rw [euclid_sym b a,hab,hpa] at hn
  have hh := congrArg (fun u : ℝ => u^2) hd
  simp only [sq_abs] at hh
  have h : altitude q a b = -altitude p a b := by linarith
  rw [h] at hh
  linarith

def Opp (p a b : Point) := b-p = -(a-p)

theorem Opp.distance (h : Opp p a b) (ha : euclid p a = 1) : euclid a b = 2 := by
  have he : a-b = (2:ℝ) • (a-p) := by
    rw [← sub_sub_sub_cancel_right a b p,show b-p = _ from h,two_smul]; abel
  rw [← len_sub,he,len_smul,len_sub,euclid_sym a p,ha]
  norm_num

theorem Opp.unique (h : Opp p a b) (ha : euclid p a = 1)
    (hqa : euclid q a = 1) (hqb : euclid q b = 1) : q = p := by
  have he : blend a b (1/2) = p := by
    have hh := congrArg Prod.fst h
    have hh' := congrArg Prod.snd h
    simp at hh hh'
    ext <;> simp [blend] <;> linarith
  have hm := blend_sq a b q (1/2)
  rw [he,h.distance ha,euclid_sym a q,hqa,euclid_sym b q,hqb] at hm
  exact (zero_iff.mp (sq_eq_zero_iff.mp (show euclid p q ^ 2 = 0 by linarith))).symm

theorem unit_collinear (ha : euclid p a = 1) (hb : euclid p b = 1)
    (hn : a ≠ b) (hd : det (a-p) (b-p) = 0) : Opp p a b := by
  have he := dot_sq (a-p) (b-p)
  rw [len_sub,len_sub,euclid_sym a p,euclid_sym b p,ha,hb,hd] at he
  have hg := cosine_rule a p b
  rw [ha,hb] at hg
  rcases sq_eq_one_iff.mp (show dot (a-p) (b-p)^2 = 1 by linarith) with h|h
  · exact (hn (zero_iff.mp (sq_eq_zero_iff.mp (show euclid b a^2 = 0 by linarith))).symm).elim
  · have hl : len ((b-p)+(a-p)) ^ 2 =
        len (a-p)^2+len (b-p)^2+2*dot (a-p) (b-p) := by
      simp [len_sq,dot,euclid_sq]; ring
    rw [len_sub,len_sub,euclid_sym a p,euclid_sym b p,ha,hb,h] at hl
    exact eq_neg_of_add_eq_zero_left (zero_iff.mp (sq_eq_zero_iff.mp
      (show len ((b-p)+(a-p))^2 = 0 by linarith)))

variable {ι : Type} {H : Finset ι} {i j k l : ι}

theorem cover_three (hn : H.card ≤ 3) (hi : i ∈ H) (hj : j ∈ H) (hk : k ∈ H)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hl : l ∈ H) :
    l = i ∨ l = j ∨ l = k := by
  have hs : ({i,j,k} : Finset ι) ⊆ H := by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> assumption
  have hc : H = ({i,j,k} : Finset ι) :=
    (Finset.eq_of_subset_of_card_le hs (by simpa [hij,hik,hjk] using hn)).symm
  simpa [hc] using hl

structure StarNet (x : ι → Point) (H : Finset ι) (R : ι → ι → Prop) : Prop where
  inj : Function.Injective x
  card : H.card ≤ 3
  symm : ∀ {i j}, R i j → R j i
  unit : ∀ {i j}, R i j → euclid (x i) (x j) = 1
  cover : ∀ {i j}, R i j → i ∈ H ∨ j ∈ H
  balance : ∀ {i j}, R i j → (∃ k, R i k ∧ Opp (x i) (x j) (x k)) ∨
    ∃ k l, R i k ∧ R i l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l

variable {x : ι → Point} {R : ι → ι → Prop}

theorem StarNet.ne (g : StarNet x H R) (h : R i j) : i ≠ j := by
  rintro rfl
  simpa using g.unit h

theorem StarNet.outer (g : StarNet x H R) (h : R i j) (hi : i ∉ H) : j ∈ H :=
  (g.cover h).resolve_left hi

end RsaFormal.ForceFront.DiskDecision
