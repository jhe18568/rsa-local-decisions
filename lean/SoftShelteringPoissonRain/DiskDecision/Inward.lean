import SoftShelteringPoissonRain.DiskDecision.Filling
import SoftShelteringPoissonRain.DiskDecision.DelayedWait

/-! # A fourth winner close to the pole of a circle empty through all three anchors -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


namespace Filled

variable {z : Point} {v : ℝ} {a : Box} {q : RowT 4} {X : Sky}

def innerSites (a : Box) : Triple := layout a ∘ Pocket.inner

theorem inner_share (a) (i j) :
    share (origin a) (innerSites a i) (innerSites a j) =
      (1+gap a)^2 * sin (Pocket.alpha a j-Pocket.alpha a i) := by
  simp [innerSites,xi,share,det,orbit,sin_sub]
  ring

theorem inner_strict (ha : Valid a) : strictSupport (origin a) (innerSites a) := by
  have h := (center_bounds ha.tilt).1
  rw [center_sines] at h
  have h₁ := sin_le_one (Pocket.alpha a 1-Pocket.alpha a 0)
  have h₂ := sin_le_one (Pocket.alpha a 2-Pocket.alpha a 1)
  have h₃ := sin_le_one (Pocket.alpha a 0-Pocket.alpha a 2)
  have hp : 0 < (1+gap a)^2 := by have := ha.small.1; positivity
  simp only [strictSupport,inner_share]
  constructor
  · exact mul_pos hp (by linarith)
  · exact ⟨mul_pos hp (by linarith),mul_pos hp (by linarith)⟩

theorem inner_weights (ha : Valid a) :
    ∃ w, Support (origin a) (1+gap a) (innerSites a) w ∧ ∀ i, 0 < w i := by
  apply positive_weights (inner_strict ha) _ (fun _ _ hij => (ha.inner_pair hij).le)
  intro i
  rw [euclid_sym,innerSites,Function.comp_apply,xi,orbit_dist _ (zero_le_one.trans ha.inner_band.1)]

structure Inward (z : Point) (v : ℝ) (q : RowT 4) (X : Sky) : Prop where
  win : ∀ i, q i ∈ winnersAt (arena z) X
  order : StrictMono (Prod.snd ∘ q)
  frame : supported (anchors q)
  strict : strictSupport (centerOf (anchors q)) (anchors q)
  band : sizeOfCircle (anchors q) ∈ Ioo 1 (1+v)
  center : euclid (centerOf (anchors q)) z < 1
  close : euclid (centerOf (anchors q)) (q 3).1.2 < 6*(sizeOfCircle (anchors q)-1)
  empty : vacantThrough z X (anchors q) (q 2).2

theorem Inward.acute (h : Inward z v q X) :
    ∃ w, Support (centerOf (anchors q)) (sizeOfCircle (anchors q)) (anchors q) w ∧
      ∀ i, 0 < w i := by
  obtain ⟨_,w,hw⟩ := h.frame
  exact positive_weights h.strict hw.radial hw.sep

theorem Inward.local (h : Inward z v q X) (j : Fin 4) : q j ∈ localTable z X := by
  obtain ⟨hr,w,hw⟩ := h.frame
  refine ⟨h.win j,(euclid_tri _ (centerOf (anchors q)) _).trans ?_⟩
  rw [euclid_sym]
  cases j using Fin.lastCases with
  | last =>
    change euclid _ (q 3).1.2 + _ ≤ _
    linarith [h.close,h.center,hr.2]
  | cast i =>
    change euclid _ (anchors q i) + _ ≤ _
    rw [hw.radial]
    linarith [hr.2,h.center]

theorem inward_meas (z v) : Rule.Borel (Inward z v) := by
  let E := RowT 4 × Sample
  have ha : Measurable (fun u : E => anchors u.1) := (corners_meas _).comp measurable_fst
  have hp := centerOf_meas.comp ha
  have hr := sizeOfCircle_meas.comp ha
  have hq (i : Fin 4) : Measurable (fun u : E => u.1 i) := (measurable_pi_apply _).comp measurable_fst
  have hs (i j : Fin 3) : Measurable (fun u : E =>
      share (centerOf (anchors u.1)) (anchors u.1 i) (anchors u.1 j)) := by
    have hi := ((measurable_pi_apply i).comp ha).sub hp
    have hj := ((measurable_pi_apply j).comp ha).sub hp
    exact (hi.fst.mul hj.snd).sub (hi.snd.mul hj.fst)
  have he (q X) : Inward z v q X ↔
      (∀ i, q i ∈ winnersAt (arena z) X) ∧ StrictMono (Prod.snd ∘ q) ∧
      supported (anchors q) ∧ strictSupport (centerOf (anchors q)) (anchors q) ∧
      sizeOfCircle (anchors q) ∈ Ioo 1 (1+v) ∧ euclid (centerOf (anchors q)) z < 1 ∧
      euclid (centerOf (anchors q)) (q 3).1.2 < 6*(sizeOfCircle (anchors q)-1) ∧
      vacantThrough z X (anchors q) (q 2).2 :=
    ⟨fun h => ⟨h.win,h.order,h.frame,h.strict,h.band,h.center,h.close,h.empty⟩,
      fun ⟨a,b,c,d,e,f,g,h⟩ => ⟨a,b,c,d,e,f,g,h⟩⟩
  have ho : Measurable (fun u : E => StrictMono (Prod.snd ∘ u.1)) :=
    Measurable.forall fun i => Measurable.forall fun j =>
      measurable_const.imp (measurableSet_lt (hq i).snd (hq j).snd).mem
  have hw : Measurable (fun u : E => strictSupport (centerOf (anchors u.1)) (anchors u.1)) :=
    (measurableSet_lt measurable_const (hs 1 2)).mem.and
    ((measurableSet_lt measurable_const (hs 2 0)).mem.and
      (measurableSet_lt measurable_const (hs 0 1)).mem)
  unfold Rule.Borel
  simp_rw [he]
  exact (Measurable.forall fun i => winner_joint z measurable_snd (hq i)).and
    (ho.and ((supported_meas.comp ha).and (hw.and ((measurableSet_Ioo.mem.comp hr).and
      ((measurableSet_lt (euclid_meas hp measurable_const) measurable_const).mem.and
        ((measurableSet_lt (euclid_meas hp (hq 3).fst.snd)
          (measurable_const.mul (hr.sub_const _))).mem.and
          (vacant_meas z measurable_snd ha (hq 2).snd)))))))

end Filled

end RsaFormal.ForceFront.DiskDecision
