import SoftShelteringPoissonRain.DiskDecision.Chord

/-! # Quantitative coalescence forces the same two heavy labels -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {p q z x y : Point} {X : Sky} {r s : ℝ} {a b : Triple} {w v : Weights}

theorem Peak.opposite (hp : Peak z X p r a w) (hq : Peak z X q s b v) (i) :
    s ≤ euclid q (a i) := by
  obtain ⟨u,hu,he⟩ := hp.old i
  rw [← he]
  exact hq.empty u.1 ⟨u,hu,rfl⟩

theorem Peak.diff_sq (hp : Peak z X p r a w) (hq : Peak z X q s b v) :
    |r^2-s^2| ≤ euclid p q^2 := by
  have h₁ := (hp.other (hp.opposite hq) (zero_le_one.trans hq.high.le)).1
  have h₂ := (hq.other (hq.opposite hp) (zero_le_one.trans hp.high.le)).1
  rw [euclid_sym q p] at h₂
  rw [abs_le]
  constructor <;> linarith

theorem Peak.narrow (hp : Peak z X p r a w) (hq : Peak z X q s b v) {i} (hi : heavy w i) :
    |dot (a i-p) (q-p)| ≤ 3*euclid p q^2 := by
  refine ((hp.other (hp.opposite hq) (zero_le_one.trans hq.high.le)).2 i hi).trans ?_
  linarith [(abs_le.mp (hp.diff_sq hq)).2]

def NearAxis (p q x : Point) :=
  9/10 ≤ euclid x p ∧ euclid x p ≤ 4/3 ∧
    |dot (q-p) (x-p)| ≤ euclid p q/10

theorem NearAxis.side_bounds (h : NearAxis p q x) :
    4/5*euclid p q ≤ |det (q-p) (x-p)| ∧ |det (q-p) (x-p)| ≤ 4/3*euclid p q := by
  have he := dot_sq (q-p) (x-p)
  rw [len_sub,len_sub,euclid_sym q p] at he
  have hn := euclid_nn p q
  have hl := pow_le_pow_left₀ (show (0:ℝ) ≤ 9/10 by norm_num) h.1 2
  have hu := pow_le_pow_left₀ (euclid_nn _ _) h.2.1 2
  have hw := pow_le_pow_left₀ (abs_nonneg _) h.2.2 2
  rw [sq_abs] at hw
  constructor
  · rw [← sq_le_sq₀ (by positivity) (abs_nonneg _),sq_abs]
    linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg (euclid p q)),he,hw,sq_nonneg (euclid p q)]
  · rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
    linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg (euclid p q)),he,sq_nonneg (dot (q-p) (x-p))]

theorem NearAxis.close (hx : NearAxis p q x) (hy : NearAxis p q y)
    (hd : p ≠ q) (hs : side p q x = side p q y) : euclid x y < 1 := by
  have hn : 0 < euclid p q := (euclid_nn _ _).lt_of_ne (Ne.symm (mt zero_iff.mp hd))
  have h₁ : |dot (q-p) (x-p)-dot (q-p) (y-p)| ≤ euclid p q/5 := by
    exact (abs_sub _ _).trans (by linarith [hx.2.2,hy.2.2])
  have h₂ : |det (q-p) (x-p)-det (q-p) (y-p)| ≤ 3/5*euclid p q := by
    obtain ⟨hl,hu⟩ := hx.side_bounds
    obtain ⟨hl',hu'⟩ := hy.side_bounds
    simp only [side,decide_eq_decide] at hs
    rw [abs_le]
    rcases le_or_gt 0 (det (q-p) (x-p)) with h|h
    · rw [abs_of_nonneg h] at hl hu
      rw [abs_of_nonneg (hs.mp h)] at hl' hu'
      constructor <;> linarith
    · rw [abs_of_neg h] at hl hu
      rw [abs_of_neg (lt_of_not_ge fun he => h.not_ge (hs.mpr he))] at hl' hu'
      constructor <;> linarith
  have he := projected_span (q-p) p x y
  rw [len_sub,euclid_sym q p] at he
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at h₃ h₄
  rw [← sq_lt_sq₀ (euclid_nn _ _) zero_le_one]
  apply (mul_lt_mul_iff_right₀ (sq_pos_of_pos hn)).mp
  linarith only [h₃,h₄,he,sq_pos_of_pos hn]

theorem near_sides (hp : Peak z X p r a w) (hq : Peak z X q s b v)
    (hd : euclid p q ≤ 1/100) :
    (∀ i, heavy w i → NearAxis p q (a i)) ∧ (∀ i, heavy v i → NearAxis p q (b i)) := by
  have hn := euclid_nn p q
  constructor
  · intro i hi
    have he := hp.narrow hq hi
    rw [NearAxis,euclid_sym (a i) p,hp.radial,dot_comm]
    exact ⟨by linarith [hp.high],by linarith [hp.low],by nlinarith⟩
  · intro i hi
    have he := hq.narrow hp hi
    rw [euclid_sym q p,abs_le] at he
    have ht : dot (q-p) (b i-p) = euclid p q^2 - dot (b i-q) (p-q) := by
      simp [dot,euclid_sq]; ring
    rw [NearAxis,ht,abs_le]
    have h₁ := euclid_tri q p (b i)
    have h₂ := euclid_tri (b i) q p
    rw [hq.radial,euclid_sym q p,euclid_sym p (b i)] at h₁
    rw [euclid_sym (b i) q,hq.radial,euclid_sym q p] at h₂
    exact ⟨by linarith [hq.high],by linarith [hq.low],by constructor <;> nlinarith⟩

theorem shared_anchor (hr : RegularRain (arena z) plane X)
    (hp : Peak z X p r a w) (hq : Peak z X q s b v)
    (hd : p ≠ q) (hd' : euclid p q ≤ 1/100) {i} (hi : heavy w i) :
    ∃ j, heavy v j ∧ b j = a i := by
  obtain ⟨ha,hb⟩ := near_sides hp hq hd'
  obtain ⟨j,k,hjk,hj,hk⟩ := hq.two (zero_lt_one.trans hq.high)
  have hn : side p q (b j) ≠ side p q (b k) :=
    fun he => (hq.sep _ _ hjk).not_gt ((hb _ hj).close (hb _ hk) hd he)
  have he : side p q (b j) = side p q (a i) ∨ side p q (b k) = side p q (a i) := by
    cases h : side p q (b j) <;> cases h' : side p q (b k) <;> cases h'' : side p q (a i) <;> grind
  have hf (l) (hl : heavy v l) (he : side p q (b l) = side p q (a i)) : b l = a i := by
    by_contra h
    exact (site_hard hr (hq.old l) (hp.old i) h).not_gt ((hb _ hl).close (ha _ hi) hd he)
  exact he.elim (fun h => ⟨j,hj,hf _ hj h⟩) fun h => ⟨k,hk,hf _ hk h⟩

end RsaFormal.ForceFront.DiskDecision
