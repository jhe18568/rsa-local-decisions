import SoftShelteringPoissonRain.DiskDecision.Rates

/-! # Necessary spacetime voids for a real ordered prefix without a wall -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {n : ℕ} {z : Point} {R T U : ℝ} {X : Sky} {J : Finset (Fin n)} {q : RowT n}

def halo (z : Point) (R : ℝ) := ball z (R+4)

def unionSlabs (z : Point) (R : ℝ) (J : Finset (Fin n)) (q : RowT n) :=
  ⋃ j ∈ J, stage z R (coords z q) j ×ˢ Ioo 0 (q j).2

theorem stage_meas (z R) (x : Table (Fin n)) (j : Fin n) :
    MeasurableSet (stage z R x j) :=
  (ball_meas _ _).inter (Measurable.forall fun _ => measurable_const.imp
    (measurableSet_le measurable_const ((euclid_cont _).comp
      (continuous_snd.sub continuous_const)).measurable).mem).setOf

theorem slabs_meas (z R) (J : Finset (Fin n)) : ForbiddenMeas (unionSlabs z R J) := by
  have hf (i : Fin n) : Measurable (fun v : RowT n × Atom =>
      euclid (v.2.1.2-z) (coords z v.1 i)) :=
    (dist_cont (X := Point × Point) continuous_fst continuous_snd).measurable.comp
      ((measurable_snd.fst.snd.sub_const _).prodMk
        ((measurable_pi_apply i).comp ((coords_meas z).comp measurable_fst)))
  unfold ForbiddenMeas
  simp only [unionSlabs,mem_iUnion,mem_prod,stage,mem_ofPred_eq,mem_Ioo]
  exact (Measurable.exists fun j => Measurable.exists fun _ =>
    (((ball_meas _ _).mem.comp measurable_snd.fst).and
      (Measurable.forall fun i => measurable_const.imp
        (measurableSet_le measurable_const (hf i)).mem)).and
      ((measurableSet_lt measurable_const measurable_snd.snd).mem.and
        (measurableSet_lt measurable_snd.snd
          (((measurable_pi_apply j).comp measurable_fst).snd)).mem)).setOf

theorem slabs_finite (z R) (J : Finset (Fin n)) (q) : base (unionSlabs z R J q) ≠ ⊤ := by
  unfold unionSlabs
  refine ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr ?_) (measure_biUnion_finset_le _ _)
  intro j _
  refine (Bornology.IsBounded.measure_lt_top (s := stage z R (coords z q) j ×ˢ Ioo 0 (q j).2) ?_).ne
  exact
    ((Disk.win_compact _ _).isBounded.subset (inter_subset_left.trans (ball_sub _ _))).prod
      (isCompact_Icc.isBounded.subset Ioo_subset_Icc_self)

theorem slabs_in (z R) (J : Finset (Fin n)) (q) :
    unionSlabs z R J q ⊆ space (halo z R) := by
  intro p hp
  obtain ⟨j,_,h⟩ := mem_iUnion₂.mp hp
  exact ⟨h.1.1.1,h.1.1.2.trans (by linarith)⟩

theorem stage_bill (ht : ∀ j, 0 < (q j).2) {j} (hj : j ∈ J) (z R) :
    poseMeasure.real (stage z R (coords z q) j) * (q j).2 ≤ base.real (unionSlabs z R J q) := by
  let B := stage z R (coords z q) j
  have h := measureReal_mono
    (show B ×ˢ Ioo 0 (q j).2 ⊆ unionSlabs z R J q from
      subset_iUnion₂ (s := fun i _ => stage z R (coords z q) i ×ˢ Ioo 0 (q i).2) j hj)
    (slabs_finite z R J q)
  rwa [← measureReal_restrict_apply_univ,slab_base _ le_rfl,measureReal_restrict_apply_univ,
    ambient,measureReal_prod_prod,volume_real_Ioo,sub_zero,max_eq_left (ht j).le] at h

/-- All inner waiting tests use the very same empty spacetime region.
An average of their individual costs is enough and avoids a change of
time coordinates. The loose factor n affects no band exponent. -/
theorem total_bill (ht : ∀ j, 0 < (q j).2) (z R) (J : Finset (Fin n)) :
    (∑ j ∈ J, poseMeasure.real (stage z R (coords z q) j) * (q j).2) ≤
      n * base.real (unionSlabs z R J q) := by
  have h := Finset.sum_le_sum (s := J) (fun j hj => stage_bill ht hj z R)
  rw [Finset.sum_const,nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((Finset.card_le_univ J).trans_eq (Fintype.card_fin n))) measureReal_nonneg)

structure Prefix (z : Point) (R : ℝ) (J : Finset (Fin n)) (q : RowT n) (X : Sky) : Prop where
  ordered : ∀ j ∈ J, ∀ i, (q i).2 < (q j).2 → i < j
  listed : ∀ j ∈ J, ∀ p ∈ winnersAt (arena z) (X ∩ space plane),
    p.1 ∈ halo z R → p.2 < (q j).2 → p ∈ range q

theorem Prefix.no_rain (hp : Prefix z R J q X)
    (hr : RegularRain (arena z) plane (X ∩ space plane)) :
    ∀ p ∈ X, p ∈ unionSlabs z R J q → p ∈ range q := by
  intro p hx he
  obtain ⟨j,hj,⟨hb,hu⟩,_,ht⟩ := mem_iUnion₂.mp he
  have hf : p ∈ X ∩ space plane := ⟨hx,hb.1⟩
  by_cases hh : chosen (arena z) (X ∩ space plane) p
  · exact hp.listed j hj p ⟨hf,hh⟩ ⟨hb.1,hb.2.trans (by linarith)⟩ ht
  rw [decision hr.1 hf] at hh
  push Not at hh
  obtain ⟨r,hm,⟨hl,hc⟩,hw⟩ := hh
  have hd := (Disk.collision (S := arena z) rfl _ _).mp hc
  have ha : r.1 ∈ halo z R := by
    refine ⟨hm.2,(euclid_tri _ p.1.2 _).trans_lt ?_⟩
    rw [euclid_sym r.1.2 p.1.2]
    linarith [hb.2]
  obtain ⟨i,rfl⟩ := hp.listed j hj r ⟨hm,hw⟩ ha (hl.trans ht)
  have hi := hu i (hp.ordered j hj i (hl.trans ht))
  rw [coords,dist_shift] at hi
  exact (hd.not_ge hi).elim

end RsaFormal.ForceFront.DiskDecision
