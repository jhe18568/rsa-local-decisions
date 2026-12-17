import SoftShelteringPoissonRain.Pocket.Hole

/-! # All six labels beat every possible outside proposal -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {z : Point} {a : Box} {Y : State} {p : Pose} {X : Sky} {t : ℝ} {x : RowT 6}

def present (a : Box) (Y : State) := ∀ i, ∃ q ∈ Y, q.2 = layout a i

def waiting (a : Box) (Y : State) := ∀ p ∈ Y, p ∉ hole a

theorem made_six (h : Fits z a) (hr : RegularRain (arena z) plane X)
    (ho : X ⊆ earlier t) (hx : inOrder {layout a} t x) (hs : X ∩ cylinder z t = range x) :
    range x ⊆ winnersAt (arena z) X := by
  have he : centers x = layout a := hx.1
  have hc (i) : (x i).1.2 = layout a i := congrFun he i
  have hy : range x ⊆ X := hs.symm.subset.trans inter_subset_left
  rintro _ ⟨i,rfl⟩
  have hp : x i ∈ X := hy ⟨_,rfl⟩
  refine ⟨hp,(decision hr.1 hp).mpr ?_⟩
  intro q hq hh _
  have hd := (Disk.collision (S := arena z) rfl _ _).mp hh.2
  rw [hc] at hd
  have hf : euclid q.1.2 z < 3 := by
    have h₁ := euclid_tri q.1.2 (layout a i) z
    rw [euclid_sym q.1.2 (layout a i)] at h₁
    linarith [(h.where_disk i).2]
  obtain ⟨j,rfl⟩ := hs.subset (show q ∈ X ∩ cylinder z t from
    ⟨hq,⟨(hr.2.2 hq).1,hf⟩,(hr.2.2 hq).2,ho hq⟩)
  have hn : i ≠ j := fun e => hh.1.ne' (congrArg (fun k => (x k).2) e)
  rw [hc] at hd
  exact (h.1.apart hn).not_ge hd.le

theorem initial_six (h : Fits z a) (hr : RegularRain (arena z) plane X)
    (ho : X ⊆ earlier t) (hx : inOrder {layout a} t x) (hs : X ∩ cylinder z t = range x) :
    present a (seen (arena z) X) ∧ waiting a (seen (arena z) X) := by
  have he : centers x = layout a := hx.1
  have hc (i) : (x i).1.2 = layout a i := congrFun he i
  have hh := made_six h hr ho hx hs
  constructor
  · intro i
    have hw : (x i).1 ∈ (arena z).F := (hs.symm.subset (mem_range_self i)).2.1
    exact ⟨_,(seen_mem hr).mpr ⟨hw,(x i).2,hh (mem_range_self i)⟩,hc i⟩
  · intro p hp hf
    obtain ⟨hw,u,hu⟩ := (seen_mem hr).mp hp
    obtain ⟨i,hi⟩ := hs.subset (show (p,u) ∈ X ∩ cylinder z t from
      ⟨hu.1,hw,(hr.2.2 hu.1).2,ho hu.1⟩)
    have he' := hc i
    rw [hi] at he'
    have h₁ := hf.2 i
    rw [← he'] at h₁
    norm_num [euclid] at h₁

theorem present.mono {U : State} (ha : present a Y) (h : Y ⊆ U) : present a U :=
  fun i => by obtain ⟨q,hq,he⟩ := ha i; exact ⟨q,h hq,he⟩

theorem avoids (hp : p ∈ free (arena z) Y) (hi : present a Y) : clear a p := by
  intro i
  obtain ⟨q,hq,h⟩ := hi i
  rw [← h]
  exact le_of_not_gt fun he => hp.2 q hq ((Disk.collision rfl _ _).mpr he)

theorem clear_member (hl : Legal (arena z) Y) (hi : present a Y) (hp : p ∈ Y)
    (hn : ∀ i, p.2 ≠ layout a i) : clear a p := by
  intro i
  obtain ⟨q,hq,h⟩ := hi i
  rw [← h]
  exact le_of_not_gt fun he => hl.2 _ hp _ hq (by rintro rfl; exact hn i h)
    ((Disk.collision rfl _ _).mpr he)

theorem unblocked (h : Fits z a) (hl : Legal (arena z) Y) (hi : present a Y)
    (hw : waiting a Y) (hp : p ∈ hole a) : p ∈ free (arena z) Y := by
  refine ⟨h.hole_in hp,?_⟩
  intro q hq he
  have hn (i) : q.2 ≠ layout a i := by
    intro hh
    have hh' := (Disk.collision (S := arena z) rfl p q).mp he
    rw [hh] at hh'
    exact (hp.2 i).not_gt hh'
  exact hw q hq (h.1.only_block hp (hl.1 q hq).1 (clear_member hl hi hq hn) he)

theorem no_old_hit (h : Fits z a) (hl : Legal (arena z) Y) (hi : present a Y)
    (hw : waiting a Y) : ¬ (query z).hit Y := by
  rintro ⟨p,hp,hc⟩
  have hd := ((target_set z).subset hc).2
  have hn (i) : p.2 ≠ layout a i := by
    rintro he
    rw [he] at hd
    exact (h.where_disk i).1.not_ge hd.le
  exact hw p hp (h.only_cover hc (clear_member hl hi hp hn))

theorem available_cover (h : Fits z a) (hl : Legal (arena z) Y) (hi : present a Y)
    (hw : waiting a Y) : (query z).V Y = hole a ∩ (query z).C :=
  Set.ext fun _ => ⟨fun hp => ⟨h.only_cover hp.1 (avoids hp.2 hi),hp.1⟩,
    fun hp => ⟨hp.2,unblocked h hl hi hw hp.1⟩⟩

end RsaFormal.ForceFront.Pocket
