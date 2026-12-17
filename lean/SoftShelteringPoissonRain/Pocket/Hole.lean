import SoftShelteringPoissonRain.Pocket.Density

/-! # The actual local observation, available pocket and all its possible conflicts -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

def arena (z : Point) : Scene :=
  ⟨Disk.K,Disk.compact,Disk.solid,ball z 3,ball_meas _ _,
    (Disk.win_compact z 3).isBounded.subset (ball_sub _ _),1,zero_lt_one⟩

def query (z : Point) := covers (arena z) z

theorem target_set (z : Point) : (query z).C = ball z (1/2) := by
  have he : (query z).C = ground (arena z) plane z := by
    have he := ground_eq (S := arena z) rfl z
    ext p
    change p ∈ ball z 3 ∧ p ∈ fiber (interior Disk.K) z ↔ p ∈ ground (arena z) plane z
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
      ⟨⟨h.1,(he.subset h).2.trans (by norm_num)⟩,h.2⟩⟩
  rw [he,ground_eq (S := arena z) rfl]

theorem enclosing_query (z : Point) : (query z).Encloses plane := by
  refine ⟨fun _ h => h.1,?_⟩
  intro p hp q hq hc
  have hd (k) (hk : k ∈ (query z).C) : euclid k.2 z < 1/2 := ((target_set z).subset hk).2
  have hh : euclid p.2 z < 3/2 := by
    rcases hp with hp|hp
    · linarith [hd p hp]
    obtain ⟨u,hu,he⟩ := hp.2
    exact (euclid_tri _ u.2 _).trans_lt (by
      linarith [(Disk.collision (S := arena z) rfl _ _).mp he,hd u hu])
  refine ⟨hq,(euclid_tri q.2 p.2 z).trans_lt ?_⟩
  rw [euclid_sym q.2 p.2]
  linarith [(Disk.collision (S := arena z) rfl _ _).mp hc]

def clear (a : Box) (p : Pose) := ∀ i, 1 ≤ euclid p.2 (layout a i)

def hole (a : Box) := {p ∈ ball (origin a) (6*gap a) | clear a p}

def size (a : Box) := poseMeasure.real (hole a)

def Fits (z : Point) (a : Box) := Valid a ∧ euclid (origin a) z < 1/2 + gap a/4

theorem hole_meas (a : Box) : MeasurableSet (hole a) :=
  (ball_meas _ _).inter (Measurable.forall fun i => (measurableSet_le measurable_const
    ((euclid_cont (layout a i)).comp continuous_snd).measurable).mem).setOf

theorem hole_bounded (a : Box) : Bornology.IsBounded (hole a) :=
  (Disk.win_compact _ _).isBounded.subset (inter_subset_left.trans (ball_sub _ _))

variable {z : Point} {a : Box} {p q : Pose} {cross : Bool} {H : ℝ}

theorem chart_fits (hH : H ≤ 1/48) (h : a ∈ chart z cross H) : Fits z a :=
  ⟨chart_valid hH h,near (cross := cross) (chart_valid hH h).small.1 h.1⟩

theorem Fits.close (h : Fits z a) : euclid (origin a) z < 25/48 := by
  linarith [h.2,h.1.small.2]

theorem Fits.where_disk (h : Fits z a) (i : Fin 6) :
    euclid (layout a i) z ∈ Ioo (1/2:ℝ) 2 := by
  have h₁ := euclid_tri (layout a i) z (origin a)
  rw [euclid_sym z] at h₁
  exact ⟨by linarith [(h.1.radii i).1,h.1.small.1,h.2],
    (euclid_tri _ (origin a) _).trans_lt (by linarith [(h.1.radii i).2,h.close])⟩

theorem placed (hH : H ≤ 1/48) (z : Point) (cross) :
    contained (layout '' chart z cross H) z := by
  rintro _ ⟨a,ha,rfl⟩ i
  exact ((chart_fits hH ha).where_disk i).2.trans (by norm_num)

theorem Fits.hole_in (h : Fits z a) (hp : p ∈ hole a) : p ∈ (arena z).F :=
  ⟨hp.1.1,(euclid_tri p.2 (origin a) z).trans_lt (by linarith [hp.1.2,h.close,h.1.small.2])⟩

theorem Valid.available (h : Valid a) (hp : p ∈ ball (origin a) (gap a)) : p ∈ hole a := by
  refine ⟨⟨hp.1,by linarith [hp.2,h.small.1]⟩,fun i => ?_⟩
  have ht := euclid_tri (layout a i) p.2 (origin a)
  rw [euclid_sym (layout a i) p.2] at ht
  linarith [(h.radii i).1,hp.2]

theorem Valid.local (h : Valid a) (hp : p ∈ plane) (hc : clear a p)
    (hl : euclid p.2 (origin a) ≤ 3/2) : p ∈ hole a := by
  refine ⟨⟨hp,lt_of_not_ge fun hh => ?_⟩,hc⟩
  obtain ⟨j,hj⟩ := h.annulus hh hl
  exact (hc j).not_gt hj

theorem Fits.only_cover (h : Fits z a) (hp : p ∈ (query z).C) (hc : clear a p) :
    p ∈ hole a := by
  rw [target_set] at hp
  apply h.1.local hp.1 hc
  have ht := euclid_tri p.2 z (origin a)
  rw [euclid_sym z] at ht
  linarith [hp.2,h.close]

theorem Valid.only_block (h : Valid a) (hp : p ∈ hole a) (hq : q ∈ plane)
    (hc : clear a q) (he : (arena z).collide p q) : q ∈ hole a := by
  apply h.local hq hc
  have ht := euclid_tri q.2 p.2 (origin a)
  rw [euclid_sym q.2 p.2] at ht
  linarith [(Disk.collision (S := arena z) rfl _ _).mp he,hp.1.2,h.small.2]

theorem Valid.clique (h : Valid a) (hp : p ∈ hole a) (hq : q ∈ hole a) :
    (arena z).collide p q := by
  rw [Disk.collision rfl]
  refine (euclid_tri _ (origin a) _).trans_lt ?_
  rw [euclid_sym (origin a)]
  linarith [hp.1.2,hq.1.2,h.small.2]

end RsaFormal.ForceFront.Pocket
