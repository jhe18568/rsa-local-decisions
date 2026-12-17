import SoftShelteringPoissonRain.DiskDecision.Merging

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {p q z : Point} {X : Sky} {r s h u : ℝ} {a b : Triple} {w v : Weights}

theorem Support.injective (hp : Support p r a w) : Function.Injective a := by
  intro i j he
  by_contra hn
  have h := hp.sep i j hn
  rw [he,zero_dist] at h
  norm_num at h

theorem Support.chord_length (hp : Support p r a w) (hr : r ≤ 5/4) (i j) :
    euclid (a j) (a i) ≤ 3 := by
  apply (euclid_tri _ p _).trans
  rw [euclid_sym (a j),hp.radial,hp.radial]
  linarith

theorem width_sum {A B d D : ℝ} (hD : 0 ≤ D) (hD' : D ≤ 3)
    (hd : d ∈ Ioc (u/2) u) (hd' : 0 < d)
    (he : |A+B| * d = D*|r^2-s^2|)
    (hf : |A-B| = D*d) (hl : |r^2-s^2| ≤ d^2) (hb : |r^2-s^2| ≤ 3*h) :
    |A+B| ≤ 18*(h/u) ∧ |A+B| ≤ 3*u ∧ |A| ≤ 3*u := by
  have hu := hd'.trans_le hd.2
  have hm : |A+B| ≤ D*d := by
    apply (mul_le_mul_iff_left₀ hd').mp
    rw [he,mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_left hl hD
  have h' := hm.trans (mul_le_mul hD' hd.2 hd'.le (by norm_num))
  refine ⟨?_,h',?_⟩
  · rw [← mul_div_assoc,le_div_iff₀ hu]
    linarith only [he,mul_le_mul hD' hb (abs_nonneg _) (by norm_num),
      mul_le_mul_of_nonneg_left hd.1.le (abs_nonneg (A+B))]
  · have hk := (abs_le.mp (hf.trans_le (mul_le_mul hD' hd.2 hd'.le (by norm_num))))
    rw [abs_le]
    constructor <;> linarith [abs_le.mp h']

theorem Peak.coalescing (hr : RegularRain (arena z) plane X)
    (hp : Peak z X p r a w) (hq : Peak z X q s b v)
    (hpq : p ≠ q) (hd : euclid p q ∈ Ioc (u/2) u) (hu : u ≤ 1/100)
    (hr' : r ≤ 1+h) (hs' : s ≤ 1+h) :
    ∃ i j k l, i ≠ j ∧ k ≠ l ∧ a i = b k ∧ a j = b l ∧
      |altitude p (a i) (a j) + altitude q (a i) (a j)| ≤ 18*(h/u) ∧
      |altitude p (a i) (a j) + altitude q (a i) (a j)| ≤ 3*u ∧
      |altitude p (a i) (a j)| ≤ 3*u := by
  obtain ⟨i,j,hij,hi,hj⟩ := hp.two (zero_lt_one.trans hp.high)
  obtain ⟨k,_,hk⟩ := shared_anchor hr hp hq hpq (hd.2.trans hu) hi
  obtain ⟨l,_,hl⟩ := shared_anchor hr hp hq hpq (hd.2.trans hu) hj
  have hn := hp.injective.ne hij
  have he : k ≠ l := by rintro rfl; exact hn (hk.symm.trans hl)
  refine ⟨i,j,k,l,hij,he,hk.symm,hl.symm,?_⟩
  have ha := (hp.radial i).trans (hp.radial j).symm
  have hb : euclid q (a i) = s := by rw [← hk,hq.radial]
  have hc : euclid q (a i) = euclid q (a j) := by rw [hb,← hl,hq.radial]
  have hw := chord_sum ha hc hn
  rw [hp.radial,hb] at hw
  have hd' : 0 < euclid p q := (euclid_nn _ _).lt_of_ne (Ne.symm (mt zero_iff.mp hpq))
  refine width_sum (euclid_nn _ _) (hp.chord_length hp.low i j) hd hd'
    hw (chord_difference ha hc) (hp.diff_sq hq) ?_
  rw [abs_le]
  constructor <;> nlinarith [hp.high,hp.low,hq.high,hq.low]

end RsaFormal.ForceFront.DiskDecision
