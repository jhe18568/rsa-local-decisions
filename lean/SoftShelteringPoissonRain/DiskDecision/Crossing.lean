import SoftShelteringPoissonRain.DiskDecision.ThinBound

/-! # Summable thin-hole costs in the low-free-area event -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

def crossesAlone (z : Point) (h : ℝ) :=
  {ω | ∃ t, mass z (before t (raw ω)) ≤ π/16*h^2 ∧ crossing z (before t (raw ω)) h}

def shortEvent (z : Point) (h : ℝ) :=
  hasPeak z h (fun p _ => offset z p ≤ splitFactor*h)

def longEvent (z : Point) (h : ℝ) (j : ℕ) :=
  oneBand z (h/2^j) (2*splitFactor*h*2^j) (1/2^j)

theorem short_or_long (z : Point) {h : ℝ} (hh : 0 < h) :
    crossesAlone z h ⊆ shortEvent z h ∪ ⋃ j, longEvent z h j := by
  rintro ω ⟨t,hm,p,r,a,w,hp,hr,he,i,j,hij,h₁⟩
  rcases le_or_gt (offset z p) (splitFactor*h) with hd|hd
  · exact .inl ⟨t,p,r,a,w,hp,hr,hd⟩
  obtain ⟨k,hk,h₂,h₃⟩ := thin_bin hh ⟨hp.high,hr⟩ (abs_nonneg _) h₁ (he.trans hm) hd
  exact .inr (mem_iUnion.mpr ⟨k,t,p,r,a,w,hp,hk,h₂,i,j,hij,h₃⟩)

theorem long_price :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ z h, h ∈ Ioc 0 ε →
      storm.real (⋃ j, longEvent z h j) ≤ C*h^2 := by
  obtain ⟨ε,C,hε,hC,h⟩ := three_price
  have hs := split_pos
  refine ⟨ε,4*C*splitFactor,hε,by positivity,?_⟩
  intro z a ha
  have h₀ := ha.1
  refine (union_halves (A := longEvent z a)
    (show 0 ≤ 2*C*splitFactor*a^2 by positivity) ?_).trans_eq (by ring)
  intro j
  have h₁ : a/2^j ∈ Icc 0 ε :=
    ⟨by positivity,(div_le_self h₀.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans ha.2⟩
  refine (mul_le_mul_of_nonneg_right
    (h z _ (2*splitFactor*a*2^j) (1/2^j) h₁ (by positivity) (by positivity))
    (show 0 ≤ (2:ℝ)^j by positivity)).trans_eq ?_
  field_simp

theorem crossing_price :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ z h, h ∈ Ioc 0 ε →
      storm.real (crossesAlone z h) ≤ C*h^2 := by
  obtain ⟨ε,C,hε,hC,h₁⟩ := long_price
  obtain ⟨δ,D,hδ,hD,h₂⟩ := near_price
  have hs := split_pos
  refine ⟨min ε δ,D*splitFactor+C,lt_min hε hδ,by positivity,?_⟩
  intro z h hh
  have h₀ := hh.1
  have hl := h₁ z h ⟨hh.1,(le_min_iff.mp hh.2).1⟩
  have hu := h₂ z h (splitFactor*h) ⟨h₀.le,(le_min_iff.mp hh.2).2⟩ (by positivity)
  refine (measureReal_mono (short_or_long z hh.1)).trans
    ((measureReal_union_le _ _).trans ((add_le_add hu hl).trans_eq ?_))
  ring

end RsaFormal.ForceFront.DiskDecision
