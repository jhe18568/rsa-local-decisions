import SoftShelteringPoissonRain.DiskDecision.Sites

/-! # Reduction of a prescribed point to one thin peak or two empty circles -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {z x p : Point} {X : Sky} {r h : ℝ} {a : Triple} {w : Weights}

def reachCost := 6*(3+slope^2)

theorem Peak.area (hp : Peak z X p r a w) :
    π/16*(r-1)^2 ≤ mass z X := by
  have hh : r-1 ∈ Ioc (0:ℝ) (1/4) := ⟨by linarith [hp.high],by linarith [hp.low]⟩
  apply bulk_area hh (by linarith [hp.loc] : euclid p z ≤ 5)
  rw [add_sub_cancel]
  exact hp.empty

theorem Peak.thin_axis (hp : Peak z X p r a w) (hx : strict z X x)
    (hl : euclid p x^2 ≤ slope^2*(r-1)) :
    ∃ i j, i ≠ j ∧ |altitude p (a i) (a j)| * euclid p x ≤ reachCost*(r-1) := by
  obtain ⟨i,j,hij,hi,hj⟩ := hp.two (zero_lt_one.trans hp.high)
  have he (k) : dot (a k-p) (x-p) ≤ (3+slope^2)*(r-1)/2 := by
    obtain ⟨q,hq,hq'⟩ := hp.old k
    have hn : 1 < euclid x (a k) := hq' ▸ hx q.1 ⟨q,hq,rfl⟩
    have hh := cosine_rule (a k) p x
    rw [hp.radial] at hh
    nlinarith [hp.high,hp.low]
  have hh := hp.thin (by linarith [hp.low]) he hi hj
  rw [len_sub,euclid_sym x p] at hh
  exact ⟨i,j,hij,by unfold reachCost; linarith only [hh]⟩

theorem from_center (hr : RegularRain (arena z) plane X) (hh : Small h)
    (hm : mass z X < π/16*h^2) (hx : strict z X x) (hz : euclid x z ≤ 2) :
    ∃ p r a w, Peak z X p r a w ∧ r ≤ 1+h ∧
      euclid p x^2 ≤ slope^2*(r-1) ∧
      π/16 * portion slope * (r-1) * euclid p x ≤ mass z X ∧
      ∃ i j, i ≠ j ∧ |altitude p (a i) (a j)| * euclid p x ≤ reachCost*(r-1) := by
  obtain ⟨S,hS,hc,hd⟩ := finite_sites hr
  obtain ⟨c,hc',hx'⟩ := hS.strict_cut hx
  obtain ⟨p,r,h₁,h₂,h₃,h₄,h₅⟩ := peak_exists hc' hx' hd hc hh.1 (hS.low hz hh.1 hm c) hh.2
  obtain ⟨a,w,ha,hw⟩ := h₄.triple hd
  have hl : euclid p x ≤ 1/2 := h₅.trans
    ((mul_le_mul_of_nonneg_left (sqrt_le_sqrt (show r-1 ≤ h by linarith)) slope_nn).trans hh.2)
  have hp : Peak z X p r a w := by
    have hl' := (euclid_tri p x z).trans (show euclid p x + euclid x z ≤ 3 by linarith)
    exact ⟨hw,fun i => ((hS _).mp (ha i)).1,hl',
      hS.full (by linarith) (by linarith [hh.1.2]) h₃,h₁,by linarith [hh.1.2]⟩
  have hl₂ : euclid p x^2 ≤ slope^2*(r-1) := by
    have hf := pow_le_pow_left₀ (euclid_nn _ _) h₅ 2
    rw [mul_pow,sq_sqrt (by linarith)] at hf
    exact hf
  refine ⟨p,r,a,w,hp,h₂,hl₂,?_,hp.thin_axis hx hl₂⟩
  apply tube_area ⟨by linarith,by linarith [hh.1.2]⟩ _ hx hl₂ (by linarith [hp.loc]) (by linarith)
  rw [add_sub_cancel]
  exact hp.empty

def offset (z p : Point) := |euclid p z - 1/2|

def crossing (z : Point) (X : Sky) (h : ℝ) :=
  ∃ p r a w, Peak z X p r a w ∧ r ≤ 1+h ∧
    π/16 * portion slope * (r-1) * offset z p ≤ mass z X ∧
    ∃ i j, i ≠ j ∧ |altitude p (a i) (a j)| * offset z p ≤ reachCost*(r-1)

def competing (z : Point) (X : Sky) (h : ℝ) :=
  ∃ p r a w q s b v, Peak z X p r a w ∧ Peak z X q s b v ∧ p ≠ q ∧
    r ≤ 1+h ∧ s ≤ 1+h ∧ offset z p ≤ euclid p q

theorem from_crossing (hr : RegularRain (arena z) plane X) (hh : Small h)
    (hm : mass z X < π/16*h^2) (hx : strict z X x) (hz : euclid x z ≤ 2)
    (hc : ¬ crossing z X h) :
    ∃ p r a w, Peak z X p r a w ∧ r ≤ 1+h ∧ euclid p x < offset z p := by
  obtain ⟨p,r,a,w,hp,h₁,_,h₂,i,j,hij,h₃⟩ := from_center hr hh hm hx hz
  refine ⟨p,r,a,w,hp,h₁,lt_of_not_ge fun h => hc ⟨p,r,a,w,hp,h₁,?_,i,j,hij,?_⟩⟩
  · exact (mul_le_mul_of_nonneg_left h (by
      have := portion_pos slope
      have := sub_pos.mpr hp.high
      positivity)).trans h₂
  · exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans h₃

/-- The ground width is charged to the same configuration, without
integrating over z or conditioning on a randomly selected pair. -/
theorem from_pending (hr : RegularRain (arena z) plane X) (hh : Small h)
    (hm : mass z X < π/16*h^2) (ha : test z true X) :
    crossing z X h ∨ competing z X h := by
  by_cases hc : crossing z X h
  · exact .inl hc
  obtain ⟨x,y,hx,hy,hxy,hx',hy'⟩ := competing_centers hr ha
  have hz : euclid y z ≤ 2 := by
    linarith [euclid_tri y x z,euclid_sym y x]
  obtain ⟨p,r,a,w,hp,hr',hl⟩ := from_crossing hr hh hm hx' (by linarith) hc
  obtain ⟨q,s,b,v,hq,hs',hl'⟩ := from_crossing hr hh hm hy' hz hc
  unfold offset at hl hl'
  have h₁ : euclid p z < 1/2 := by
    by_contra! he
    rw [abs_of_nonneg (sub_nonneg.mpr he)] at hl
    linarith [euclid_tri p x z]
  have h₂ : 1/2 < euclid q z := by
    by_contra! he
    rw [abs_of_nonpos (sub_nonpos.mpr he)] at hl'
    linarith [euclid_tri y q z,euclid_sym q y]
  refine .inr ⟨p,r,a,w,q,s,b,v,hp,hq,by rintro rfl; linarith,hr',hs',?_⟩
  rw [offset,abs_of_neg (sub_neg.mpr h₁)]
  linarith [euclid_tri q p z,euclid_sym q p]

end RsaFormal.ForceFront.DiskDecision
