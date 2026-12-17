import SoftShelteringPoissonRain.Positive.Support

/-! # The four-way support test without a clique restriction -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

variable {S : Scene} {Ω C D : Set Pose} {z : Point} {r d : ℝ}

theorem loss_iff (h : Setup S Ω C z r d) (hv : 0 < poseMeasure C)
    (hd : MeasurableSet D) (hb : Bornology.IsBounded D) (hs : D ⊆ Ω \ C)
    (hi : (Ω \ C) ∩ belt S C ⊆ D) :
    0 < emptyProb S Ω C ⊤ ↔ threat S C D := by
  let Q := {miss Ω C ⊤ z r d with V := D}
  have h' := (h.negative ⊤).borel
  have hv' : Q.Valid := ⟨hs,(miss_valid Ω C ⊤ z r d).sep⟩
  have hb' : Q.Borel := ⟨h'.domain,hd,h'.test,h'.marked,h'.windows⟩
  have ha : Q.A = space C := by simp [Q,miss]
  have he : Q.Sees S := ⟨fun _ hp => hp.elim,fun p hp q hq hc =>
    hi ⟨hq,p.1,hp.1,sym S hc⟩⟩
  have eq : Q.H S = storm (hitEvent S Ω C ⊤)ᶜ := miss_price S h.subset ⊤ z r d
  rw [emptyProb,measureReal_def,ENNReal.toReal_pos_iff,← eq]
  have hf : poseMeasure C ≠ ⊤ := h.bounded.measure_lt_top.ne
  exact ⟨fun hh => kill_necessary hv' hb' he hb h.target hf hv ha trivial hh.1,
    fun hh => ⟨kill_suffices hv' hb' hb h.target hf ha trivial hh,measure_lt_top _ _⟩⟩

def allowed (S : Scene) (Y : Set Pose) := (belt S Y)ᶜ

theorem allowed_mem (S : Scene) (Y : Set Pose) (p) :
    p ∈ allowed S Y ↔ ∀ q ∈ Y, ¬ S.collide p q := by simp [allowed,belt]

theorem allowed_meas (S : Scene) (Y : Set Pose) : MeasurableSet (allowed S Y) :=
  (belt_open S Y).measurableSet.compl

def leftOver (S : Scene) (Ω : Set Pose) (Y : Set Pose) := Ω ∩ allowed S Y

def outsiders (S : Scene) (Ω C : Set Pose) := (Ω \ C) ∩ belt S C

def opportunity (S : Scene) (Ω C : Set Pose) (Y : Set Pose) :=
  hitProb S (leftOver S Ω Y) (leftOver S C Y) ⊤

theorem Setup.restrict (h : Setup S Ω C z r d) (Y : Set Pose) :
    Setup S (leftOver S Ω Y) (leftOver S C Y) z r d :=
  ⟨h.domain.inter (allowed_meas S _),by
      obtain ⟨b,hb⟩ := h.turns; exact ⟨b,fun p hp => hb p hp.1⟩,
    h.target.inter (allowed_meas S _),inter_subset_inter_left _ h.subset,
    inter_subset_left.trans h.encloses,h.reach,h.radius,h.distance⟩

theorem Setup.reach_out (h : Setup S Ω C z r d) :
    outsiders S Ω C ⊆ Ω ∩ around z (r+d) := by
  rintro p ⟨hp,q,hq,hc⟩
  exact ⟨hp.1,(euclid_tri _ q.2 _).trans ((add_le_add (h.reach hc)
    (show euclid q.2 z ≤ r from h.encloses hq)).trans_eq (add_comm d r))⟩

def liveMass (S : Scene) (C : Set Pose) (Y : Set Pose) := poseMeasure (leftOver S C Y)
def danger (S : Scene) (Ω C : Set Pose) (Y : Set Pose) :=
  threat S (leftOver S C Y) (leftOver S (outsiders S Ω C) Y)

/-- The given history is used only through the set Y of past accepted
poses. Here p refers to a new hit even when Y has already hit C. -/
theorem support (h : Setup S Ω C z r d) (Y : Set Pose) :
    let p := opportunity S Ω C Y
    let v := liveMass S C Y
    (p = 0 ↔ v = 0) ∧ (p = 1 ↔ 0 < v ∧ ¬ danger S Ω C Y) ∧
      (0 < p ∧ p < 1 ↔ 0 < v ∧ danger S Ω C Y) := by
  let H := h.restrict Y
  let D := leftOver S (outsiders S Ω C) Y
  have hd : MeasurableSet D := ((h.domain.diff h.target).inter
    (belt_open S C).measurableSet).inter (allowed_meas S _)
  have hb : Bornology.IsBounded D :=
    (around_bounded h.turns z (r+d)).subset (inter_subset_left.trans h.reach_out)
  have hs : D ⊆ leftOver S Ω Y \ leftOver S C Y :=
    fun _ hp => ⟨⟨hp.1.1.1,hp.2⟩,fun h' => hp.1.1.2 h'.1⟩
  have hi : outsiders S (leftOver S Ω Y) (leftOver S C Y) ⊆ D := by
    rintro p ⟨hp,q,hq,hc⟩
    exact ⟨⟨⟨hp.1.1,fun h => hp.2 ⟨h,hp.1.2⟩⟩,q,hq.1,hc⟩,hp.1.2⟩
  let p := opportunity S Ω C Y
  let v := liveMass S C Y
  let q := emptyProb S (leftOver S Ω Y) (leftOver S C Y) ⊤
  have hsum : p + q = 1 := prob_sum S H.domain H.target ⊤
  have hz : p = 0 ↔ v = 0 := plus_zero H
  have hp : 0 < p ↔ 0 < v := by
    have hp' : 0 ≤ p := measureReal_nonneg
    rw [lt_iff_le_and_ne,and_iff_right hp',ne_comm,Ne,hz,← Ne,← pos_iff_ne_zero]
  have hq : 0 ≤ q := measureReal_nonneg
  have he (hv : 0 < v) : 0 < q ↔ danger S Ω C Y := loss_iff H hv hd hb hs hi
  refine ⟨hz,⟨fun h' => ?_,fun hh => ?_⟩,⟨fun hh => ?_,fun hh => ?_⟩⟩
  · have hv := hp.mp (show 0 < p by rw [show p = 1 from h']; norm_num)
    exact ⟨hv,fun hh => by linarith only [hsum,show p = 1 from h',(he hv).mpr hh]⟩
  · have hh' := not_lt.mp fun h' => hh.2 ((he hh.1).mp h')
    exact show p = 1 by linarith
  · have hv := hp.mp hh.1
    exact ⟨hv,(he hv).mp (by linarith only [hsum,show p < 1 from hh.2])⟩
  · exact ⟨hp.mpr hh.1,show p < 1 by linarith only [hsum,(he hh.1).mpr hh.2]⟩

end RsaFormal.ForceFront.Positive
