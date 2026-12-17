import SoftShelteringPoissonRain.DiskDecision.PeakBounds
import SoftShelteringPoissonRain.DiskDecision.SquareBound

/-! # A dyadic price for a thin open component in a small common free area -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {z p : Point} {s h r : ℝ} {a : Triple} {w : Weights} {D : Set Point} {X : Sky}

theorem Summit.witness (hr : RegularRain (arena z) plane X)
    (hp : Summit z (X ∩ byTime s) D p r a w) (hb : r ≤ 1+h) :
    peakWitness z s h X p a := by
  refine ⟨r,w,hp.toSupport,⟨hp.high,hb⟩,hp.low,by linarith [hp.loc],?_,?_⟩
  · intro i
    obtain ⟨q,hq,hq'⟩ := hp.old i
    rw [winners_inclusive hr.1] at hq
    exact ⟨q,hq.1,hq.2,hq'⟩
  · intro q hq ht
    exact hp.empty q.1 ⟨q,(winners_inclusive hr.1 s).symm.subset ⟨hq,ht⟩,rfl⟩

theorem strict_hole (hd : D ∈ holes z X) (x) (hx : x ∈ D) : strict z X x := by
  obtain ⟨u,_,_,rfl⟩ := hd
  exact connectedComponentIn_subset _ _ hx

def stretch := 2 * reachCost * (π/16) / areaFactor

theorem stretch_pos : 0 < stretch := by
  unfold stretch reachCost
  have := areaFactor_pos
  positivity

def thinWidth (j : ℕ) := stretch / ((2:ℝ)^j)^2

theorem thinWidth_pos (j) : 0 < thinWidth j := div_pos stretch_pos (by positivity)

theorem Summit.long_thin (hp : Summit z X D p r a w) (hd : D ∈ holes z X)
    (hh : Small h) (hb : r ≤ 1+h) (hm : mass z X < π/16*h^2)
    {j : ℕ} (hl : 2^j*h ≤ holeDiam D) : thinAt (thinWidth j) a := by
  obtain ⟨i,l,hil⟩ := hp.toSupport.has_longest
  rw [hp.toSupport.longest_iff hil]
  let k := chordHeight p (a i) (a l)
  have hk : 0 ≤ k := euclid_nn _ _
  have ha := hp.area (strict_hole hd) hh hb
  have ht := hp.thin (strict_hole hd) hil
  have hv := areaFactor_pos
  have hc : 0 < 2*reachCost := by unfold reachCost; positivity
  have hL : k * ((2:ℝ)^j*h)^2 ≤ 2*reachCost * ((r-1)*holeDiam D) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg (by positivity) hh.1.1.le) hl 2) hk).trans ?_
    rw [sq,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ht hp.width.1
  have he : areaFactor * ((r-1)*holeDiam D) ≤ π/16*h^2 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg (r-1))) hv.le).trans
      (ha.trans hm.le)
  rw [mul_pow,← mul_assoc] at hL
  rw [thinWidth,le_div_iff₀ (by positivity),stretch,le_div_iff₀ hv]
  apply le_of_mul_le_mul_right _ (pow_pos hh.1.1 2)
  change k * _ * _ * _ ≤ _
  calc
    _ = areaFactor * (k * (2^j)^2 * h^2) := by ring
    _ ≤ areaFactor * (2*reachCost * ((r-1)*holeDiam D)) := mul_le_mul_of_nonneg_left hL hv.le
    _ = 2*reachCost * (areaFactor * ((r-1)*holeDiam D)) := by ring
    _ ≤ 2*reachCost * (π/16*h^2) := mul_le_mul_of_nonneg_left he hc.le
    _ = _ := by ring

def diameterPrice (z : Point) (s h : ℝ) (X : Sky) (p : Point) :=
  ENNReal.ofReal h * (peaks z s h X).indicator (fun _ => 1) p +
  ∑' j, ENNReal.ofReal (2^(j+1)*h) *
    (thinPeaks z s h (thinWidth j) X).indicator (fun _ => (1:ℝ≥0∞)) p

theorem Summit.diameter_price (hr : RegularRain (arena z) plane X)
    (hp : Summit z (X ∩ byTime s) D p r a w) (hd : D ∈ holes z (X ∩ byTime s))
    (hh : Small h) (hb : r ≤ 1+h) (hm : mass z (X ∩ byTime s) < π/16*h^2) :
    ENNReal.ofReal (holeDiam D) ≤ diameterPrice z s h X p := by
  have hw := hp.witness hr hb
  rw [diameterPrice,indicator_of_mem (peaks_iff.mpr ⟨a,hw⟩),mul_one]
  rcases le_total (holeDiam D) h with hl|hl
  · exact (ENNReal.ofReal_le_ofReal hl).trans le_self_add
  obtain ⟨j,h₁,h₂⟩ := exists_nat_pow_near ((one_le_div hh.1.1).mpr hl) (by norm_num :
    (1:ℝ) < 2)
  have hu := hp.long_thin hd hh hb hm ((le_div_iff₀ hh.1.1).mp h₁)
  refine le_trans ?_ (le_add_left (ENNReal.le_tsum j))
  rw [indicator_of_mem (thinPeaks_iff.mpr ⟨a,hw,hu⟩),mul_one]
  exact ENNReal.ofReal_le_ofReal ((div_lt_iff₀ hh.1.1).mp h₂).le

end RsaFormal.ForceFront.DiskDecision
