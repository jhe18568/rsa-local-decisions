import SoftShelteringPoissonRain.DiskDecision.OpenPieces
import SoftShelteringPoissonRain.DiskDecision.Longest

/-! # Actual open components of the available-center set in the plane -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


def lowField (z : Point) (X : Sky) (h : ℝ) :=
  ∀ y, euclid y z ≤ 4 → ∃ q ∈ positions (arena z) X, euclid y q.2 ≤ 1+h

def hole (z : Point) (X : Sky) (x : Point) :=
  connectedComponentIn {u | strict z X u} x

def holes (z : Point) (X : Sky) :=
  {D | ∃ x, strict z X x ∧ euclid x z ≤ 5/2 ∧ hole z X x = D}

variable {S : Finset Point} {z x y p : Point} {X : Sky} {h r : ℝ} {D : Set Point}
  {a : Triple} {w : Weights}

theorem low_of_mass (hh : Small h) (hm : mass z X < π/16*h^2) : lowField z X h := by
  intro y hy
  by_contra! hn
  exact hm.not_ge (bulk_area hh.1 (by linarith : euclid y z ≤ 5) (fun q hq => (hn q hq).le))

theorem LocalSites.ceiling (hs : LocalSites z X S) (hh : Small h)
    (hl : lowField z X h) (hx : euclid x z ≤ 5/2) (y) (hy : euclid y x ≤ 1) :
    ∃ a ∈ S, euclid y a ≤ 1+h := by
  have hz : euclid y z ≤ 4 := (euclid_tri y x z).trans (by linarith)
  obtain ⟨_,⟨q,hq,rfl⟩,hq'⟩ := hl y hz
  refine ⟨q.1.2,(hs _).mpr ⟨⟨q,hq,rfl⟩,(euclid_tri _ y z).trans_lt ?_⟩,hq'⟩
  rw [euclid_sym _ y]
  linarith [hh.1.2]

theorem LocalSites.open_sub (hs : LocalSites z X S) :
    {u | strict z X u} ⊆ openings S := by
  intro u hu a ha
  obtain ⟨q,hq,rfl⟩ := ((hs _).mp ha).1
  exact hu q.1 ⟨q,hq,rfl⟩

theorem LocalSites.open_full (hs : LocalSites z X S) (hy : euclid y z ≤ 4)
    (ho : y ∈ openings S) : strict z X y := by
  rintro _ ⟨q,hq,rfl⟩
  by_contra! hn
  have hw : q.1.2 ∈ S := (hs _).mpr ⟨⟨q,hq,rfl⟩,(euclid_tri _ y z).trans_lt (by
    rw [euclid_sym _ y]; linarith)⟩
  exact (ho _ hw).not_ge hn

theorem hole_eq (hs : LocalSites z X S) (hc : S.card ≤ 256) (hd : hard S)
    (hh : Small h) (hl : lowField z X h) (hx : strict z X x) (hz : euclid x z ≤ 5/2) :
    hole z X x = openPiece S x := by
  have ht := hs.ceiling hh hl hz
  obtain ⟨a,ha,_⟩ := ht x (by simp)
  have hu := hs.open_sub hx
  have hb (y) (hy : y ∈ openPiece S x) : euclid y x ≤ 1/2 :=
    (low_open_radius ⟨a,ha⟩ hu hd hc hh ht hy).trans hh.2
  refine Subset.antisymm (connectedComponentIn_mono _ hs.open_sub)
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hu) ?_)
  intro y hy
  exact hs.open_full ((euclid_tri y x z).trans (by linarith [hb y hy]))
    (connectedComponentIn_subset _ _ hy)

/-- The maximum is attained inside D, and controls the distance to every
point in D with its own excess, even when much smaller than the initial ceiling. -/
structure Summit (z : Point) (X : Sky) (D : Set Point) (p : Point) (r : ℝ)
    (a : Triple) (w : Weights) : Prop extends Peak z X p r a w where
  member : p ∈ D
  maximum : ∀ y ∈ D, ∃ q ∈ positions (arena z) X, euclid y q.2 ≤ r
  radius : ∀ y ∈ D, euclid y p ≤ slope*√(r-1)

theorem hole_summit (hr : RegularRain (arena z) plane X) (hh : Small h)
    (hl : lowField z X h) (hD : D ∈ holes z X) :
    IsOpen D ∧ IsCompact (closure D) ∧
      (∀ y ∈ D, strict z X y ∧ euclid y z ≤ 3) ∧
      ∃ p r a w, Summit z X D p r a w ∧ r ≤ 1+h := by
  obtain ⟨x,hx,hz,rfl⟩ := hD
  obtain ⟨S,hS,hc,hd⟩ := finite_sites hr
  have ht := hS.ceiling hh hl hz
  have hu := hS.open_sub hx
  have he := hole_eq hS hc hd hh hl hx hz
  obtain ⟨hk,p,r,hp,hh',hs,hm,hb,hy⟩ := open_maximum hu hd hc hh ht
  have hx' : x ∈ openPiece S x := mem_connectedComponentIn hu
  have hd' : euclid p z ≤ 3 := by
    have hf : euclid x p ≤ 1/2 := (hy x hx').trans
      ((mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith [hh'.2])) slope_nn).trans hh.2)
    have hg := euclid_tri p x z
    rw [euclid_sym p x] at hg
    linarith
  obtain ⟨a,w,ha,hw⟩ := hm.triple hd
  have hpe : Peak z X p r a w :=
    ⟨hw,fun i => ((hS _).mp (ha i)).1,hd',hS.full (by linarith)
      (by linarith [hh'.2,hh.1.2]) hs,hh'.1,by linarith [hh'.2,hh.1.2]⟩
  rw [he]
  refine ⟨(openings_open S).connectedComponentIn,hk,?_,p,r,a,w,⟨hpe,hp,?_,hy⟩,hh'.2⟩
  · intro y h
    have hr' := (low_open_radius ⟨a 0,ha 0⟩ hu hd hc hh ht h).trans hh.2
    exact ⟨connectedComponentIn_subset _ _ (he.symm.subset h),
      (euclid_tri y x z).trans (by linarith)⟩
  · intro y h
    obtain ⟨b,hb',h'⟩ := hb y h
    obtain ⟨q,hq,rfl⟩ := ((hS _).mp hb').1
    exact ⟨_,⟨q,hq,rfl⟩,h'⟩

end RsaFormal.ForceFront.DiskDecision
