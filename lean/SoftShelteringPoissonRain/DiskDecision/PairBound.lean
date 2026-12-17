import SoftShelteringPoissonRain.DiskDecision.Crossing

/-! # Prices for separated and coalescing empty circles on the same trajectory -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

def hasPair (z : Point) (h : ℝ) (P : Point → Point → Prop) :=
  {ω | ∃ t p r a w q s b v, Peak z (before t (raw ω)) p r a w ∧
    Peak z (before t (raw ω)) q s b v ∧ p ≠ q ∧ r ≤ 1+h ∧ s ≤ 1+h ∧ P p q}

def closeEvent (z : Point) (h u : ℝ) :=
  hasPair z h (fun p q => euclid p q ∈ Ioc (u/4) u)

def groundEvent (z : Point) (h u : ℝ) :=
  hasPair z h (fun p q => euclid p q ∈ Ioc (u/4) u ∧ offset z p ≤ euclid p q)

def farEvent (z : Point) (h δ : ℝ) :=
  hasPair z h (fun p q => δ ≤ euclid p q)

theorem far_price {δ : ℝ} (hd : 0 < δ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ z h, h ∈ Icc 0 ε →
      storm.real (farEvent z h δ) ≤ C*h^2 := by
  obtain ⟨ε,C,hε,hC,h⟩ := (two_ok hd).real costs_finite
  refine ⟨ε/2,4*C,by positivity,by positivity,?_⟩
  intro z u hu
  have he : 2*u ∈ Icc 0 ε := ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hp := h _ (tiny_two he he) z
  rw [costs_widths2 he.1 he.1] at hp
  refine le_trans (b := eventCost (twoPeaks δ (widths2 (2*u) (2*u))) z)
    (cost_mono ?_) (hp.trans_eq (by ring))
  filter_upwards [plane_regular z] with ω hr
  rintro ⟨t,p,r,a,w,q,s,b,v,hp,hq,_,hh,hs,hd⟩
  exact separated_mark hr hp hq hh hs hd

theorem joint_bounds {h u : ℝ} (hh : 0 ≤ h) (hu : 0 < u) :
    0 ≤ jointWidth h u ∧ jointWidth h u ≤ 3*u ∧ jointWidth h u*u ≤ 72*h := by
  unfold jointWidth
  exact ⟨le_min (by positivity) (by positivity),min_le_left _ _,
    (le_div_iff₀ hu).mp (min_le_right _ _)⟩

theorem close_price :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ z h u, h ∈ Icc 0 ε → u ∈ Ioc 0 ε →
      storm.real (closeEvent z h u) ≤ C*h*jointWidth h u*√u := by
  obtain ⟨ε,C,hε,hC,h⟩ := close_ok.real extra_finite
  refine ⟨min (1/100) (ε/3),4*C,by positivity,by positivity,?_⟩
  intro z a u ha hu
  have ha' := ha.1
  have hu' := hu.1
  obtain ⟨h₀,h₁,_⟩ := joint_bounds ha' hu'
  have h₂ : 3*u ∈ Icc 0 ε := ⟨by positivity,by linarith [(le_min_iff.mp hu.2).2]⟩
  have h₃ : 2*a ∈ Icc 0 ε := ⟨by positivity,by linarith [(le_min_iff.mp ha.2).2]⟩
  have hs := h _ (tiny_three h₂ ⟨h₀,h₁.trans h₂.2⟩ h₃) z
  rw [extra_widths3 h₀ h₃.1,sqrt_mul (by norm_num : (0:ℝ) ≤ 3)] at hs
  refine le_trans (b := eventCost (closePair (closeIndex a u)) z) (cost_mono ?_) (hs.trans ?_)
  · filter_upwards [plane_regular z] with ω hr
    rintro ⟨t,p,r,f,w,q,s,g,v,hp,hq,hn,hh,hs,hd⟩
    exact (merge_mark hr hp hq hh hs hd (le_min_iff.mp hu.2).1 hn).1
  · have he : √(3:ℝ) ≤ 2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ C*jointWidth a u*(2*a)*√u by positivity)]

/-- The ground width cancels the inverse separation. -/
theorem ground_price :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ z h u, h ∈ Icc 0 ε → u ∈ Ioc 0 ε →
      storm.real (groundEvent z h u) ≤ C*h^2*√u := by
  obtain ⟨ε,C,hε,hC,h⟩ := close_ground_ok.real extra_finite
  refine ⟨min (1/100) (ε/3),576*C,by positivity,by positivity,?_⟩
  intro z a u ha hu
  have ha' := ha.1
  have hu' := hu.1
  obtain ⟨h₀,h₁,h₄⟩ := joint_bounds ha' hu'
  have h₂ : 3*u ∈ Icc 0 ε := ⟨by positivity,by linarith [(le_min_iff.mp hu.2).2]⟩
  have h₃ : 2*a ∈ Icc 0 ε := ⟨by positivity,by linarith [(le_min_iff.mp ha.2).2]⟩
  have hs := h _ (tiny_four h₂ (show 2*u ∈ Icc 0 ε from ⟨by positivity,by linarith [h₂.2]⟩)
    ⟨h₀,h₁.trans h₂.2⟩ h₃) z
  rw [extra_widths4 (by positivity) h₀ h₃.1,sqrt_mul (by norm_num : (0:ℝ) ≤ 3)] at hs
  refine le_trans (b := eventCost (closeGround (nearIndex a u)) z) (cost_mono ?_) (hs.trans ?_)
  · filter_upwards [plane_regular z] with ω hr
    rintro ⟨t,p,r,f,w,q,s,g,v,hp,hq,hn,hh,hs,hd,hz⟩
    exact (merge_mark hr hp hq hh hs hd (le_min_iff.mp hu.2).1 hn).2 (hz.trans hd.2)
  · have he : √(3:ℝ) ≤ 2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linarith only [mul_le_mul_of_nonneg_left he
      (show 0 ≤ C*(2*u*(jointWidth a u*(2*a)))*√u by positivity),
      mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 8*C*a*√u by positivity)]

end RsaFormal.ForceFront.DiskDecision
