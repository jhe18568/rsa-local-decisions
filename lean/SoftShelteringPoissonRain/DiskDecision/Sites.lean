import SoftShelteringPoissonRain.DiskDecision.Tube

/-! # Local finite sets extracted from the unbounded accepted configuration -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {z x p : Point} {X : Sky} {h r : ℝ} {S : Finset Point}

def site (z : Point) (X : Sky) (a : Point) :=
  ∃ q ∈ winnersAt (arena z) X, q.1.2 = a

theorem site_hard (hr : RegularRain (arena z) plane X) {a b}
    (ha : site z X a) (hb : site z X b) (h : a ≠ b) : 1 ≤ euclid a b := by
  obtain ⟨p,hp,rfl⟩ := ha
  obtain ⟨q,hq,rfl⟩ := hb
  exact le_of_not_gt fun hh =>
    winners_compatible hr.1 hr.2.1 hp hq (fun e => h (by rw [e]))
      ((Disk.collision rfl _ _).mpr hh)

def LocalSites (z : Point) (X : Sky) (S : Finset Point) :=
  ∀ a, a ∈ S ↔ site z X a ∧ euclid a z < 7

theorem finite_sites (hr : RegularRain (arena z) plane X) :
    ∃ S, LocalSites z X S ∧ S.card ≤ 256 ∧ hard S := by
  let U := {a | site z X a ∧ euclid a z < 7}
  have hn (s : Finset Point) (hs : (↑s : Set Point) ⊆ U) : s.card ≤ 256 := by
    let e := s.equivFin.symm
    have he (i) : ∃ q ∈ winnersAt (arena z) X, q.1.2 = (e i).val := (hs (e i).2).1
    choose q hq hq' using he
    refine pack q ?_ hr hq ?_
    · intro i j h
      apply e.injective
      exact Subtype.ext (by rw [← hq',h,hq'])
    · intro i
      refine ⟨(hr.2.2 (hq i).1).1,?_⟩
      rw [hq']
      exact (hs (e i).2).2
  have hf : U.Finite := by
    by_contra hi
    obtain ⟨s,hs,he⟩ := Set.Infinite.exists_subset_card_eq hi 257
    exact (by norm_num : ¬ 257 ≤ (256:ℕ)) (he ▸ hn s hs)
  refine ⟨hf.toFinset,fun a => hf.mem_toFinset,hn _ hf.coe_toFinset.subset,?_⟩
  exact fun _ ha _ hb => site_hard hr (hf.mem_toFinset.mp ha).1 (hf.mem_toFinset.mp hb).1

theorem LocalSites.full (hs : LocalSites z X S) (hp : euclid p z ≤ 4)
    (hr : r ≤ 2) (ha : p ∈ DiskDecision.safe S r) : clearance z X p r := by
  rintro q ⟨a,ha',rfl⟩
  by_contra! hn
  apply hn.not_ge
  refine ha _ ((hs _).mpr ⟨⟨a,ha',rfl⟩,(euclid_tri _ p _).trans_lt ?_⟩)
  rw [euclid_sym a.1.2 p]
  linarith

theorem LocalSites.strict_cut (hs : LocalSites z X S) (hx : strict z X x) :
    ∃ c, 1 < c ∧ x ∈ safe S c := by
  by_cases hh : S.Nonempty
  · obtain ⟨a,ha,he⟩ := S.exists_min_image (euclid x) hh
    obtain ⟨q,hq,rfl⟩ := ((hs a).mp ha).1
    exact ⟨_,hx q.1 ⟨q,hq,rfl⟩,he⟩
  · exact ⟨2,by norm_num,fun a ha => (hh ⟨a,ha⟩).elim⟩

theorem LocalSites.low (hs : LocalSites z X S) (hx : euclid x z ≤ 2)
    (hh : h ∈ Ioc (0:ℝ) (1/4)) (hm : mass z X < π/16*h^2) (c : ℝ) :
    ceilingAt S c x h := by
  intro y _ hy
  have hp : euclid y z ≤ 4 := (euclid_tri y x z).trans (by linarith)
  by_contra! hn
  exact hm.not_ge (bulk_area hh (by linarith : euclid y z ≤ 5)
    (hs.full hp (by linarith [hh.2]) (fun a ha => (hn a ha).le)))

/-- The observation window bounds the labels. The empty-circle condition
still tests all accepted centres. -/
structure Peak (z : Point) (X : Sky) (p : Point) (r : ℝ) (a : Triple) (w : Weights)
    : Prop extends Support p r a w where
  old : ∀ i, site z X (a i)
  loc : euclid p z ≤ 3
  empty : clearance z X p r
  high : 1 < r
  low : r ≤ 5/4

theorem Peak.bounded {a w} (h : Peak z X p r a w) (i) : euclid (a i) z ≤ 5 := by
  apply (euclid_tri _ p _).trans
  rw [euclid_sym (a i),h.radial]
  linarith [h.low,h.loc]

def slope := spanBound 256

theorem slope_nn : 0 ≤ slope := by unfold slope spanBound; positivity

def Small (h : ℝ) := h ∈ Ioc (0:ℝ) (1/4) ∧ slope * √h ≤ 1/2

theorem small_exists : ∃ h, Small h := by
  let d := 1/(2*(slope+1))
  have hn := slope_nn
  have hd : 0 < d := by unfold d; positivity
  have hu : d ≤ 1/2 := by unfold d; gcongr; linarith
  refine ⟨d^2,⟨sq_pos_of_pos hd,by nlinarith⟩,?_⟩
  rw [sqrt_sq hd.le]
  unfold d
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

end RsaFormal.ForceFront.DiskDecision
