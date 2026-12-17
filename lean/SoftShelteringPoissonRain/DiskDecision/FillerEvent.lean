import SoftShelteringPoissonRain.DiskDecision.Inward

/-! # A delayed centered opening produces a genuine late inward winner -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


namespace Filled

def attachLate (q : RowT 6) (p : Atom) : RowT 4 := ![q 0,q 1,q 2,p]

theorem select_attach (q p) (i : Fin 3) :
    attachLate q p i.castSucc = q (Pocket.inner i) := by fin_cases i <;> rfl

variable {q : RowT 6} {p : Atom} {X : Sky} {z : Point} {a : Box} {s T v : ℝ}

theorem attach_order (ho : StrictMono (Prod.snd ∘ q)) (ht : ∀ i, (q i).2 < s)
    (hp : s ≤ p.2) : StrictMono (Prod.snd ∘ attachLate q p) := by
  intro i j hij
  cases j using Fin.lastCases with
  | last =>
    cases i using Fin.lastCases with
    | last => exact (lt_irrefl _ hij).elim
    | cast i =>
      rw [Function.comp_apply,select_attach]
      exact (ht _).trans_le hp
  | cast j =>
    cases i using Fin.lastCases with
    | last => exact ((Fin.le_last _).not_gt hij).elim
    | cast i =>
      rw [Function.comp_apply,Function.comp_apply,select_attach,select_attach]
      exact ho (show Pocket.inner i < Pocket.inner j from hij)

theorem from_pocket (hr : RegularRain (arena z) plane X) (ha : Fits z a)
    (hb : gap a < v) (ho : inOrder {layout a} s q)
    (he : past s X ∩ Pocket.cylinder z s = range q)
    (hp : p ∈ winnersAt (arena z) X) (hc : p.1 ∈ (query z).C) (ht : s ≤ p.2) :
    Inward z v (attachLate q p) X := by
  have hw (i) : q i ∈ winnersAt (arena z) X := by
    have h := made_six ha (hr.sub inter_subset_left) inter_subset_right ho he (mem_range_self i)
    change q i ∈ winnersAt (arena z) (past s X) at h
    rw [winners_past hr.1] at h
    exact h.1
  have hd (i) : (q i).1.2 = layout a i := congrFun (show Pocket.centers q = layout a from ho.1) i
  have hu (i) : (q i).2 < s := (ho.2.2.1 i).2
  have hcl : Pocket.clear a p.1 := by
    intro i
    rw [← hd]
    have hn : p ≠ q i := by rintro rfl; exact (hu i).not_ge ht
    exact le_of_not_gt fun h => winners_compatible hr.1 hr.2.1 hp (hw i) hn
      ((Disk.collision rfl _ _).mpr h)
  have hloc := (ha.only_cover hc hcl).1.2
  have hx : anchors (attachLate q p) = innerSites a :=
    funext fun i => by rw [anchors,corners,select_attach,hd]; rfl
  obtain ⟨w,hs,_⟩ := inner_weights ha.1
  have hb' := ha.1.inner_band
  refine ⟨?_,attach_order ho.2.2.2 hu ht,?_,?_,?_,?_,?_,?_⟩
  · intro i
    cases i using Fin.lastCases with
    | last => exact hp
    | cast i => rw [select_attach]; exact hw _
  · rw [hx]
    exact hs.supported ⟨by linarith [hb'.1],by linarith [hb'.2]⟩
  · rw [hx,hs.centerOf_eq]
    exact inner_strict ha.1
  · rw [hx,hs.sizeOfCircle_eq]
    exact ⟨by linarith [ha.1.small.1],by linarith⟩
  · rw [hx,hs.centerOf_eq]
    linarith [ha.close]
  · rw [hx,hs.centerOf_eq,hs.sizeOfCircle_eq,add_sub_cancel_left,euclid_sym]
    exact hloc
  · rw [vacantThrough,hx,hs.centerOf_eq,hs.sizeOfCircle_eq]
    intro b hw' ht'
    have hb₁ : b.2 < s := ht'.trans_lt (hu 2)
    by_contra! hn
    have hc' : b ∈ Pocket.cylinder z s := by
      refine ⟨⟨(hr.2.2 hw'.1).1,(euclid_tri _ (origin a) _).trans_lt ?_⟩,
        (hr.2.2 hw'.1).2,hb₁⟩
      rw [euclid_sym b.1.2]
      linarith [ha.close,hb'.2]
    obtain ⟨j,rfl⟩ := he.subset ⟨⟨hw'.1,hb₁⟩,hc'⟩
    rw [hd,euclid_sym] at hn
    exact hn.not_ge (ha.1.radii j).1

def filledLate (z : Point) (v T : ℝ) := {ω | ∃ q, range q ⊆ raw ω ∧
  Inward z v q (raw ω) ∧ T < lastTime q}

theorem filledLate_meas (z v T) : MeasurableSet (filledLate z v T) :=
  (exists_row (P := Rule.after (Inward z v) lastTime T)
    (Rule.after_borel (inward_meas _ _) lastTime_meas _)).setOf

theorem delayed_inward (z) (hT : 6 ≤ T) :
    delayedEvent z 0 T ≤ᵐ[law plane] filledLate z (cutSize T) T := by
  have ht : 0+6 ≤ T := by linarith
  have hH := (cut_bounds (show 1 ≤ T by linarith)).2
  filter_upwards [regular (arena z) plane_meas,delayed_subset z le_rfl ht,
    finite_on_promise z (show 0 ≤ T by linarith)] with ω hr hs hf
  intro h
  have hh := (finalHit_iff hr).mp ((hf (hs h).2).lt_top)
  obtain ⟨p,hp,hc⟩ := hh
  have hu : T < p.2 := lt_of_not_ge fun he =>
    (time_hit hr (show 0 ≤ T by linarith)).mp h.2 ⟨p,hp,hc,he⟩
  obtain ⟨q,hq,hm,_⟩ := h.1
  obtain ⟨a,ha,he⟩ := hm.1.1
  have hi : inOrder {layout a} (0+6) q := ⟨he.symm,hm.1.2⟩
  have hb := exact_row (placed hH z false) hq hm
  rw [raw_cut] at hb
  have hw := from_pocket hr (chart_fits hH ha) ha.2.1.2 hi hb hp hc (ht.trans hu.le)
  exact ⟨_,range_subset_iff.mpr fun i => (hw.win i).1,hw,hu⟩

end Filled

end RsaFormal.ForceFront.DiskDecision
