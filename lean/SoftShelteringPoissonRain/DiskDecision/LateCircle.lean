import SoftShelteringPoissonRain.DiskDecision.MeasuredCircle

/-! # One last label and two genuinely different empty-circle cutoffs -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


def corners {n : ℕ} (l : Face (Fin n)) (q : RowT n) : Triple :=
  fun i => (q (l i)).1.2

theorem corners_meas {n : ℕ} (l : Face (Fin n)) : Measurable (corners l) :=
  Measurable.of_eval fun _ => (measurable_pi_apply _).fst.snd

abbrev anchors := @corners 4 Fin.castSucc
def lastTime (q : RowT 4) := (q 3).2

theorem lastTime_meas : Measurable lastTime := (measurable_pi_apply _).snd

/-- Label 3 may be the last of the three anchors. It may also be an
additional later winner. The supporting weights can include a zero. -/
structure Candidate (z : Point) (v : ℝ) (q : RowT 4) (X : Sky) : Prop where
  win : ∀ i, q i ∈ winnersAt (arena z) X
  latest : ∀ i : Fin 3, (q i.castSucc).2 ≤ lastTime q
  frame : supported (anchors q)
  band : |sizeOfCircle (anchors q) - 1| ≤ v
  center : euclid (centerOf (anchors q)) z ≤ 10
  outside : euclid (centerOf (anchors q)) (q 3).1.2 ∈ Icc (sizeOfCircle (anchors q)) 5

/-- False tests emptiness through all three anchors. True tests emptiness
through the last selected winner, which may be later than every anchor. -/
def circles (last : Bool) (z : Point) (v : ℝ) : Rule 4 := fun q X =>
  Candidate z v q X ∧ ∀ i : Fin 3, vacantThrough z X (anchors q)
    (if last then lastTime q else (q i.castSucc).2)

variable {z : Point} {q : RowT 4} {v : ℝ} {X : Sky} {last : Bool}

theorem Candidate.local (h : Candidate z v q X) (i : Fin 4) : q i ∈ localTable z X := by
  obtain ⟨hr,w,hw⟩ := h.frame
  refine ⟨h.win i,(euclid_tri _ (centerOf (anchors q)) _).trans ?_⟩
  rw [euclid_sym]
  cases i using Fin.lastCases with
  | last => change euclid _ (q 3).1.2 + _ ≤ _; linarith [h.outside.2,h.center]
  | cast i =>
    change euclid _ (anchors q i) + _ ≤ _
    linarith [hw.radial i,h.center,hr.2]

theorem circles_local (last z v) : (circles last z v).Local z :=
  fun _ _ h => h.1.local

theorem candidate_meas (z v) : Rule.Borel (Candidate z v) := by
  have he (q X) : Candidate z v q X ↔
      (∀ i, q i ∈ winnersAt (arena z) X) ∧ (∀ i : Fin 3, (q i.castSucc).2 ≤ lastTime q) ∧
      supported (anchors q) ∧ |sizeOfCircle (anchors q) - 1| ≤ v ∧
      euclid (centerOf (anchors q)) z ≤ 10 ∧ sizeOfCircle (anchors q) ≤
        euclid (centerOf (anchors q)) (q 3).1.2 ∧ euclid (centerOf (anchors q)) (q 3).1.2 ≤ 5 :=
    ⟨fun h => ⟨h.win,h.latest,h.frame,h.band,h.center,h.outside⟩,
      fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩⟩
  let E := RowT 4 × Sample
  have ha : Measurable (fun u : RowT 4 × Sample => anchors u.1) :=
    (corners_meas _).comp measurable_fst
  have hp := centerOf_meas.comp ha
  have hr := sizeOfCircle_meas.comp ha
  have hq (i : Fin 4) : Measurable (fun u : E => u.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hd := euclid_meas hp (hq 3).fst.snd
  unfold Rule.Borel
  simp_rw [he]
  exact (Measurable.forall fun i => winner_joint z measurable_snd (hq i)).and
    ((Measurable.forall fun i : Fin 3 =>
      (measurableSet_le (hq i.castSucc).snd (hq 3).snd).mem).and
      ((supported_meas.comp ha).and
        ((measurableSet_le ((show Continuous (fun t : ℝ => |t-1|) by fun_prop).measurable.comp hr) measurable_const).mem.and
          ((measurableSet_le (euclid_meas hp measurable_const) measurable_const).mem.and
            ((measurableSet_le hr hd).mem.and (measurableSet_le hd measurable_const).mem)))))

theorem circles_meas (last z v) : (circles last z v).Borel := by
  refine Measurable.and (candidate_meas z v) (Measurable.forall fun i =>
    vacant_meas z measurable_snd ((corners_meas _).comp measurable_fst) ?_)
  have hh (j : Fin 4) : Measurable (fun u : RowT 4 × Sample => (u.1 j).2) :=
    ((measurable_pi_apply j).comp measurable_fst).snd
  cases last
  · exact hh i.castSucc
  · exact hh 3

theorem circles_stronger (h : circles true z v q X) : circles false z v q X := by
  refine ⟨h.1,fun i p hp ht => h.2 0 p hp ?_⟩
  exact le_trans ht (h.1.latest i)

/-- The radius restriction follows from a small absolute band. The old
empty-circle requirement ends at the latest anchor when last = false. -/
theorem circles_iff (last z) (hv : v ≤ 1/4) (q X) :
    circles last z v q X ↔
      (∀ i, q i ∈ winnersAt (arena z) X) ∧
      (∀ i : Fin 3, (q i.castSucc).2 ≤ (q 3).2) ∧
      ∃ p r w, Support p r (anchors q) w ∧ |r-1| ≤ v ∧ euclid p z ≤ 10 ∧
        euclid p (q 3).1.2 ∈ Icc r 5 ∧
        ∀ i : Fin 3, ∀ a ∈ winnersAt (arena z) X,
          a.2 ≤ (if last then (q 3).2 else (q i.castSucc).2) → r ≤ euclid p a.1.2 := by
  constructor
  · rintro ⟨h,he⟩
    obtain ⟨_,w,hw⟩ := h.frame
    exact ⟨h.win,h.latest,_,_,w,hw,h.band,h.center,h.outside,he⟩
  · rintro ⟨hw,ht,p,r,w,hs,hb,hl,hd,he⟩
    have hr : r ∈ Icc (1/2:ℝ) (5/4) := by
      rw [abs_le] at hb
      constructor <;> linarith
    refine ⟨⟨hw,ht,hs.supported hr,?_,?_,?_⟩,?_⟩
    · rwa [hs.sizeOfCircle_eq]
    · rwa [hs.centerOf_eq]
    · rwa [hs.centerOf_eq,hs.sizeOfCircle_eq]
    · intro i
      rw [vacantThrough,hs.centerOf_eq,hs.sizeOfCircle_eq]
      exact he i

end RsaFormal.ForceFront.DiskDecision
