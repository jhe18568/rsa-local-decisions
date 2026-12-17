import SoftShelteringPoissonRain.DiskDecision.AuxiliaryBand

/-! # The last winner need only stay a fixed positive distance from the pole -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {n k : ℕ} {δ : ℝ} {l : Face (Fin n)}

def apartLocus (R δ : ℝ) (l : Face (Fin n)) (y : Fin n) :=
  locus R l ∅ ∩ {x | δ ≤ euclid (pole l x) (x y)}

theorem apart_compact (R δ : ℝ) (l : Face (Fin n)) (y : Fin n) :
    IsCompact (apartLocus R δ l y) := by
  have hk := locus_compact R l ∅
  have he : ContinuousOn (fun x => euclid (pole l x) (x y)) (locus R l ∅) := by
    have ht : Continuous (fun p : Point × Point => euclid p.1 p.2) :=
      dist_cont continuous_fst continuous_snd
    intro x hx
    exact (ht.continuousAt.comp (((pole_smooth (locus_area hx)).continuousAt).prodMk_nhds
      (continuous_apply y).continuousAt)).continuousWithinAt
  exact hk.of_isClosed_subset
    (he.preimage_isClosed_of_isClosed hk.isClosed (isClosed_Ici (a := δ))) inter_subset_left

theorem apart_tests (R) (hd : 0 < δ) (l : Face (Fin n)) (y : Fin n) :
    Criterion (apartLocus R δ l y) (oneRow (radiusScore l)) (oneRow (1/2)) (specific y) ∧
    Criterion (apartLocus R δ l y) (oneRow (radiusScore l)) (oneRow (1/2)) bonus := by
  constructor
  all_goals
    refine ⟨apart_compact _ _ _ _,fun _ h _ => radius_smooth (locus_area h.1),?_⟩
    intro x hx he
    obtain ⟨⟨w,hw⟩,_⟩ := unit_locus hx.1 (he ())
    have hy : x y ≠ pole l x := Ne.symm (mt zero_iff.mpr (hd.trans_le hx.2).ne')
    refine ⟨(locus_iff.mp hx.1).2.1.injective,fun E h => ?_⟩
    rw [one_grad,singleton_union,support_grad hw,Fintype.card_unit]
    obtain ⟨h₁,h₂⟩ := late_rank hw.radial_force h hy
  · unfold specific
    omega
  · rcases E.eq_empty_or_nonempty with he|hne
    · have hh : bonus E = 0 := by simp [bonus,he,heads]
      omega
    · rw [bonus_pos hne]
      exact h₂ hne

def apartPeak (δ : ℝ) (w : Unit → ℝ) : Query := fun _ y =>
  ⋃ l, request (fun r => apartLocus r δ l y) (oneRow (radiusScore l)) (oneRow (1/2)) w

theorem apart_ok (hd : 0 < δ) : Estimable (apartPeak δ) costs :=
  fun _ _ y => Estimate.iUnion fun l =>
    price_late (apart_tests _ hd l y).1 (apart_tests _ hd l y).2

theorem apart_belts (hd : 0 < δ) : SummableBelts (apartPeak δ) costs :=
  fun _ _ y => BeltEstimate.iUnion fun l =>
    last_belt (apart_tests _ hd l y).1 (apart_tests _ hd l y).2

variable [NeZero k]

/-- The selected k labels may include arbitrary intervening or subsequent
winners as well as the three anchors. Only the last center is restricted
relative to the pole. The disk may have been filled at any time. -/
structure ExtendedCircle (z : Point) (l : Face (Fin k)) (δ v : ℝ) (q : RowT k) (X : Sky) : Prop where
  win : ∀ j, q j ∈ localTable z X
  frame : supported (corners l q)
  band : |sizeOfCircle (corners l q)-1| ≤ v
  clear : ∀ j, finish q = (q j).2 → δ ≤ euclid (centerOf (corners l q)) (q j).1.2

theorem extended_meas (z) (l : Face (Fin k)) (δ v) :
    Rule.Borel (ExtendedCircle z l δ v) := by
  have he (q X) : ExtendedCircle z l δ v q X ↔
      (∀ j, q j ∈ localTable z X) ∧ supported (corners l q) ∧
      |sizeOfCircle (corners l q)-1| ≤ v ∧
      ∀ j, finish q = (q j).2 → δ ≤ euclid (centerOf (corners l q)) (q j).1.2 :=
    ⟨fun h => ⟨h.win,h.frame,h.band,h.clear⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩
  have ha : Measurable (fun u : RowT k × Sample => corners l u.1) :=
    (corners_meas l).comp measurable_fst
  have ht : Measurable (fun u : RowT k × Sample => finish u.1) :=
    (finish_meas k).comp measurable_fst
  have hj (j : Fin k) : Measurable (fun u : RowT k × Sample => u.1 j) :=
    (measurable_pi_apply _).comp measurable_fst
  unfold Rule.Borel
  simp only [he]
  exact (Measurable.forall fun j => localTable_meas z measurable_snd (hj j)).and
    ((supported_meas.comp ha).and
      ((measurableSet_le ((show Continuous (fun s : ℝ => |s-1|) by fun_prop).measurable.comp
        (sizeOfCircle_meas.comp ha)) measurable_const).mem.and
        (Measurable.forall fun j => (measurableSet_eq_fun ht (hj j).snd).mem.imp
          (measurableSet_le measurable_const
            (euclid_meas (centerOf_meas.comp ha) (hj j).fst.snd)).mem)))

theorem extended_records (z) (l : Face (Fin k)) (δ v) :
    Rule.Records (ExtendedCircle z l δ v) z finish (apartPeak δ (oneRow (2*v))) := by
  intro X _ q h
  obtain ⟨j,hj⟩ := finish_attained q
  refine ⟨q j,⟨(h.win j).1,(h.win j).2,?_⟩,hj⟩
  intro n u y hy _ he
  choose m hm using fun i => he (q (l i)) (h.win _).1 (h.win _).2
    ((before_finish q (l i)).trans_eq hj)
  obtain ⟨hr,w,hw⟩ := h.frame
  have hs : Support (centerOf (corners l q)-z) (sizeOfCircle (corners l q)) (coords z u ∘ m) w := by
    have hh : coords z u ∘ m = fun i => corners l q i-z := by
      funext i
      rw [Function.comp_apply,coords,hm]; rfl
    rw [hh]
    exact hw.shift z
  refine mem_iUnion.mpr ⟨m,fun _ hc hd =>
    ⟨⟨locus_iff.mpr ⟨hc,hd,_,_,_,hr,hs,by simp⟩,?_⟩,?_⟩⟩
  · change δ ≤ euclid (pole m (coords z u)) (coords z u y)
    rw [(support_chart hs).2.1,coords,dist_shift,hy]
    exact h.clear j hj
  · intro i
    change |radiusScore m (coords z u)-1/2| ≤ 2*v
    rw [(support_chart hs).2.2]
    exact energy_band hr h.band

theorem extended_moment (k : ℕ) [NeZero k] (hd : 0 < δ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ z (l : Face (Fin k)) v, v ∈ Icc 0 ε →
      moment (ExtendedCircle z l δ v) finish ≤ ENNReal.ofReal (C*v) := by
  obtain ⟨ε,C,he,hC,h⟩ := (apart_belts hd).real_moment costs_finite k
  refine ⟨ε/2,2*C,by positivity,by positivity,fun z l v hv => ?_⟩
  have hw : Tiny (oneRow (2*v)) ε := fun _ => by
    unfold oneRow
    constructor <;> linarith [hv.1,hv.2]
  have ht := h _ hw _ _ (extended_meas z l δ v) (fun _ _ hh => hh.win)
    (extended_records z l δ v)
  rw [costs_one,ENNReal.toReal_ofReal (by linarith [hv.1])] at ht
  exact ht.trans_eq (by congr 1; ring)

end RsaFormal.ForceFront.DiskDecision
