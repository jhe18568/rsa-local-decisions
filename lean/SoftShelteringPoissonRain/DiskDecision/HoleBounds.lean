import SoftShelteringPoissonRain.DiskDecision.Holes

/-! # All three geometric bounds for the Euclidean diameter of a live component -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


/-- Use the Euclidean metric of the physical disks, including in the
diameter. The ambient product norm on Point would give a different value. -/
def holeDiam (D : Set Point) := sSup (image2 euclid D D)

def areaFactor := π/64 * portion slope

theorem areaFactor_pos : 0 < areaFactor :=
  mul_pos (by positivity) (portion_pos _)

variable {z x y p : Point} {X : Sky} {h r c b : ℝ} {D : Set Point}
  {a : Triple} {w : Weights} {i j : Fin 3}

theorem diameter_le (hp : p ∈ D) (h : ∀ x ∈ D, ∀ y ∈ D, euclid x y ≤ b) :
    holeDiam D ≤ b := by
  refine csSup_le ⟨_,mem_image2_of_mem hp hp⟩ ?_
  rintro d ⟨u,hu,v,hv,rfl⟩
  exact h _ hu _ hv

theorem scaled_diameter (hp : p ∈ D) (hc : 0 ≤ c)
    (h : ∀ x ∈ D, c * euclid p x ≤ b) : c * holeDiam D ≤ 2*b := by
  rcases hc.eq_or_lt with he|he
  · rw [← he,zero_mul]
    have := h _ hp
    rw [zero_dist,mul_zero] at this
    linarith
  apply (le_div_iff₀' he).mp
  apply diameter_le hp
  intro x hx y hy
  rw [le_div_iff₀' he]
  have hu := euclid_tri x p y
  rw [euclid_sym x p] at hu
  linarith only [h _ hx,h _ hy,mul_le_mul_of_nonneg_left hu hc]

theorem Summit.dist_bound (hp : Summit z X D p r a w) (hx : x ∈ D) (hy : y ∈ D) :
    euclid x y ≤ 2*slope*√(r-1) := by
  have he := euclid_tri x p y
  rw [euclid_sym p y] at he
  linarith only [hp.radius _ hx,hp.radius _ hy,he]

theorem Summit.le_diam (hp : Summit z X D p r a w) (hx : x ∈ D) (hy : y ∈ D) :
    euclid x y ≤ holeDiam D := by
  refine le_csSup ⟨2*slope*√(r-1),?_⟩ (mem_image2_of_mem hx hy)
  rintro d ⟨u,hu,v,hv,rfl⟩
  exact hp.dist_bound hu hv

theorem Summit.width (hp : Summit z X D p r a w) :
    holeDiam D ∈ Icc 0 (2*slope*√(r-1)) :=
  ⟨(euclid_nn _ _).trans (hp.le_diam hp.member hp.member),
    diameter_le hp.member fun _ hx _ hy => hp.dist_bound hx hy⟩

theorem Summit.square (hp : Summit z X D p r a w) (hy : y ∈ D) :
    euclid p y ^ 2 ≤ slope^2*(r-1) := by
  have he := pow_le_pow_left₀ (euclid_nn _ _) (hp.radius _ hy) 2
  rw [mul_pow,sq_sqrt (by linarith [hp.high]),euclid_sym y p] at he
  exact he

theorem Summit.thin (hp : Summit z X D p r a w) (hl : ∀ y ∈ D, strict z X y)
    (hij : longest a i j) :
    chordHeight p (a i) (a j) * holeDiam D ≤ 2*reachCost*(r-1) := by
  rw [mul_assoc 2]
  apply scaled_diameter hp.member (euclid_nn _ _)
  intro y hy
  obtain ⟨k,l,hkl,hk⟩ := hp.thin_axis (hl y hy) (hp.square hy)
  have hu : thinAt |altitude p (a k) (a l)| a := by
    refine ⟨k,l,hkl,?_⟩
    rw [hp.toSupport.centerOf_eq,det_height ((hp.radial k).trans (hp.radial l).symm)]
    exact le_mul_of_one_le_left (euclid_nn _ _) (hp.sep _ _ hkl.symm)
  exact (mul_le_mul_of_nonneg_right
    ((hp.toSupport.longest_iff hij).mp hu) (euclid_nn _ _)).trans hk

theorem Summit.area (hp : Summit z X D p r a w) (hl : ∀ y ∈ D, strict z X y)
    (hh : Small h) (hb : r ≤ 1+h) :
    areaFactor * ((r-1)^2 + (r-1)*holeDiam D) ≤ mass z X := by
  have ht : r-1 ∈ Ioc (0:ℝ) (1/4) :=
    ⟨sub_pos.mpr hp.high,by linarith [hp.low]⟩
  have he (y) (hy : y ∈ D) : euclid p y ≤ 1 := by
    have hw := (hp.radius y hy).trans
      ((mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith)) slope_nn).trans hh.2)
    rw [euclid_sym]
    linarith
  have hw := scaled_diameter hp.member (show 0 ≤ π/16*portion slope*(r-1) by
      have := portion_pos slope
      have := ht.1
      positivity) fun y hy =>
    tube_area ht (by rw [add_sub_cancel]; exact hp.empty) (hl y hy)
      (hp.square hy) (by linarith [hp.loc]) (he y hy)
  have h₁ := hp.toPeak.area
  have h₂ := mul_le_mul_of_nonneg_left
    ((portion_small slope).trans (by norm_num : (1:ℝ)/8 ≤ 1))
      (show 0 ≤ π/16*(r-1)^2 by positivity)
  unfold areaFactor
  linarith only [hw,h₁,h₂,show 0 ≤ mass z X from measureReal_nonneg]

theorem hole_bounds (hr : RegularRain (arena z) plane X) (hh : Small h)
    (hl : lowField z X h) (hD : D ∈ holes z X) :
    IsOpen D ∧ IsCompact (closure D) ∧ (∀ x ∈ D, euclid x z ≤ 3) ∧
    ∃ p r a w, Summit z X D p r a w ∧ r ≤ 1+h ∧
      holeDiam D ∈ Icc 0 (2*slope*√(r-1)) ∧
      (∀ i j, longest a i j →
        chordHeight p (a i) (a j) * holeDiam D ≤ 2*reachCost*(r-1)) ∧
      areaFactor * ((r-1)^2 + (r-1)*holeDiam D) ≤ mass z X := by
  obtain ⟨ho,hk,hf,p,r,a,w,hp,hb⟩ := hole_summit hr hh hl hD
  have hs (x) (hx : x ∈ D) := (hf x hx).1
  exact ⟨ho,hk,fun x hx => (hf x hx).2,p,r,a,w,hp,hb,hp.width,
    fun _ _ hn => hp.thin hs hn,hp.area hs hh hb⟩

end RsaFormal.ForceFront.DiskDecision
