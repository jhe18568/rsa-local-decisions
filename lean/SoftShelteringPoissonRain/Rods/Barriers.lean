import SoftShelteringPoissonRain.Rods.Force

/-! # Realizing the alternative terminal fates in the same fresh rain law -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {X Y : Sky} {z a b t : ℝ} {p q : Atom}

def continues (t : ℝ) (X Y : Sky) :=
  Ordered t X Y ∧ (∀ q ∈ Y, t < q.2) ∧ Good (X ∪ Y)

theorem continues.persist (h : continues t X Y) :
    accepted X = past t (accepted (X ∪ Y)) := by
  rw [← accepted_past h.2.2,h.1.past_eq]

theorem continues.keep (h : continues t X Y) : accepted X ⊆ accepted (X ∪ Y) :=
  h.persist.subset.trans inter_subset_left

theorem requested_mem (hp : p ∈ requested a b t) :
    p.1 ∈ lane ∧ coord p ∈ Ioo a b ∧ t < p.2 ∧ p.2 < t+1 :=
  ⟨(strip_iff.mp hp.1).1,(strip_iff.mp hp.1).2,hp.2⟩

theorem group_member (h : continues t X Y) (hp : p ∈ Y) (hd : p ∈ requested a b t)
    (hl : z-2 ≤ a) (hr : b ≤ z+1) (hs : slot X (coord p))
    (hf : ∀ q ∈ Y ∩ room z t, q ≠ p → 1 ≤ |coord p - coord q|) :
    p ∈ accepted (X ∪ Y) := by
  obtain ⟨hlane,⟨ha,hb⟩,_,ht⟩ := requested_mem hd
  refine ⟨.inr hp,(rule h.2.2 (.inr hp) hlane).mpr ?_⟩
  intro q hq hlt
  by_cases he : q ∈ X
  · exact (hs q (h.persist.symm.subset ⟨hq,h.1.1 he⟩)).le
  have hy := hq.1.resolve_left he
  by_contra! hn
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hn
  have hu : q.1 ∈ strip (z-3) (z+2) :=
    strip_iff.mpr ⟨hq.2.1,show coord q ∈ Ioo _ _ from ⟨by linarith,by linarith⟩⟩
  exact hn.not_ge (hf q ⟨hy,hu,h.2.1 q hy,hlt.trans ht⟩ (fun e => hlt.ne (congrArg Prod.snd e)))

theorem force_cover (h : continues t X Y) (ha : z-1 ≤ a) (hb : b ≤ z)
    (hs : ∀ y ∈ Ioo a b, slot X y) (hd : p ∈ requested a b t) (he : Y ∩ room z t = {p}) :
    hit z (X ∪ Y) := by
  have hp : p ∈ Y := (he.symm.subset (mem_singleton p)).1
  have hx := (requested_mem hd).2.1
  have hw := group_member h hp hd (z := z) (by linarith) (by linarith) (hs _ hx)
    (fun q hq hn => (hn (he.subset hq)).elim)
  exact hit_iff.mpr ⟨p,hw,ha.trans_lt hx.1,hx.2.trans_le hb⟩

theorem force_barriers (h : continues t X Y)
    (ha : z-2 ≤ a) (hb : b ≤ z+1) (he : b ≤ a+2)
    (hl : ready X a (z-1)) (hr : ready X z b)
    (hd : p ∈ requested a (z-1) t) (hd' : q ∈ requested z b t)
    (hw : Y ∩ room z t = {p,q}) : ¬ hit z (X ∪ Y) := by
  have hp : p ∈ Y := (hw.symm.subset (by simp : p ∈ ({p,q} : Sky))).1
  have hq : q ∈ Y := (hw.symm.subset (by simp : q ∈ ({p,q} : Sky))).1
  have hx := (requested_mem hd).2.1
  have hy := (requested_mem hd').2.1
  have hs : 1 ≤ |coord p-coord q| := by
    linarith [hx.2,hy.1,neg_le_abs (coord p-coord q)]
  apply missed_between h.2.2 _ _ he
  · rcases hl with ⟨k,hk,hc⟩|hl
    · exact ⟨k,h.keep hk,hc⟩
    refine ⟨p,group_member h hp hd ha (by linarith) (hl _ hx) ?_,hx⟩
    intro u hu hn
    have hu' : u = q := (mem_insert_iff.mp (hw.subset hu)).resolve_left hn
    rwa [hu']
  · rcases hr with ⟨k,hk,hc⟩|hr
    · exact ⟨k,h.keep hk,hc⟩
    refine ⟨q,group_member h hq hd' (by linarith) hb (hr _ hy) ?_,hy⟩
    intro u hu hn
    have hu' : u = p := (mem_insert_iff.mp (hw.subset hu)).resolve_right hn
    rwa [hu',abs_sub_comm]

theorem full_continues (t : ℝ) :
    ∀ᵐ x ∂old univ t, ∀ᵐ y ∂fresh univ t, continues t (raw x) (raw y) := by
  filter_upwards [old_support univ t,
    full_ae t (P := Good) good_meas good] with x hx hy
  filter_upwards [fresh_strict univ t,hy] with y hs hr
  exact ⟨⟨hx,fun p hp => (hs p hp).not_gt⟩,hs,hr⟩

theorem force_both (ht : 0 ≤ t) (hr : Good X) (hc : clean z X)
    (hf : ∀ᵐ y ∂fresh univ t, continues t X (raw y)) :
    (active z X → 0 < fresh univ t {y | hit z (X ∪ raw y)}) ∧
    (undecided z X → 0 < fresh univ t {y | ¬ hit z (X ∪ raw y)}) := by
  constructor
  · intro ha
    obtain ⟨a,b,ha,hab,hb,hs⟩ := active_open hr ha
    refine (one_drop z ht ha hab hb).trans_le (measure_mono_ae ?_)
    filter_upwards [hf] with y hy
    rintro ⟨_,hd,he⟩
    exact force_cover hy ha hb hs hd he
  · intro hu
    obtain ⟨a,b,ha,ha',hb,hb',he,hl,hr⟩ := sides hr hc hu
    refine (two_drops ht ha ha' hb hb').trans_le (measure_mono_ae ?_)
    filter_upwards [hf] with y hy
    rintro ⟨_,hd,_,hd',hw⟩
    exact force_barriers hy ha hb' he hl hr hd hd' hw

end RsaFormal.ForceFront.Rods
