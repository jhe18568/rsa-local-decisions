import SoftShelteringPoissonRain.DiskDecision.Forbidden

/-! # Exact decomposition of the common forbidden spacetime region into waiting increments -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {n : ℕ} {q : RowT n} {J : Finset (Fin n)} {i j : Fin n}

def precTimes (J : Finset (Fin n)) (q : RowT n) (j : Fin n) :=
  insert 0 ((J.filter (· < j)).image fun i => (q i).2)

def previous (J : Finset (Fin n)) (q : RowT n) (j : Fin n) :=
  (precTimes J q j).max' (Finset.insert_nonempty _ _)

def increment (J : Finset (Fin n)) (q : RowT n) (j : Fin n) :=
  max ((q j).2-previous J q j) 0

def intervalSlab (z : Point) (R : ℝ) (J : Finset (Fin n)) (q : RowT n) (j : Fin n) :=
  stage z R (coords z q) j ×ˢ (Ico (previous J q j) (q j).2 ∩ Ioi 0)

theorem previous_nn (J : Finset (Fin n)) (q : RowT n) (j) : 0 ≤ previous J q j :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

theorem previous_le {t : ℝ} (ht : 0 ≤ t) (h : ∀ i ∈ J, i < j → (q i).2 ≤ t) :
    previous J q j ≤ t := by
  apply Finset.max'_le
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl|hx
  · exact ht
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  exact h i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2

theorem previous_ge (hi : i ∈ J) (hj : i < j) (q : RowT n) :
    (q i).2 ≤ previous J q j :=
  Finset.le_max' (precTimes J q j) _ (show (q i).2 ∈ precTimes J q j from
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hj⟩,rfl⟩))

theorem previous_lt (ht : 0 < (q j).2) (h : ∀ i ∈ J, i < j → (q i).2 < (q j).2) :
    previous J q j < (q j).2 := by
  apply (Finset.max'_lt_iff _ _).mpr
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl|hx
  · exact ht
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  exact h i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2

theorem increment_eq (ht : 0 < (q j).2) (hj : j ∈ J)
    (h : StrictMonoOn (stamps q) (↑J : Set (Fin n))) :
    increment J q j = (q j).2-previous J q j ∧ 0 < increment J q j := by
  have hi := sub_pos.mpr (previous_lt (J := J) ht (fun i hi he => h hi hj he))
  rw [increment,max_eq_left hi.le]
  exact ⟨rfl,hi⟩

theorem intervals_disjoint (z R) (J : Finset (Fin n)) (q : RowT n) :
    (↑J : Set (Fin n)).PairwiseDisjoint (intervalSlab z R J q) := by
  intro i hi j hj he
  exact disjoint_left.mpr fun _ ha hb =>
    (lt_or_gt_of_ne he).elim
      (fun h => ha.2.1.2.not_ge ((previous_ge hi h q).trans hb.2.1.1))
      (fun h => hb.2.1.2.not_ge ((previous_ge hj h q).trans ha.2.1.1))

theorem intervals_union (z R) (J : Finset (Fin n)) (q : RowT n) :
    unionSlabs z R J q = ⋃ j ∈ J, intervalSlab z R J q j := by
  ext a
  constructor
  · intro ha
    obtain ⟨j,hj,hp,h₀,h₁⟩ := mem_iUnion₂.mp ha
    let K := J.filter (fun i => a.2 < (q i).2)
    have hK : K.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨hj,h₁⟩⟩
    let k := K.min' hK
    have hk : k ∈ K := K.min'_mem hK
    have hkj : k ≤ j := K.min'_le _ (Finset.mem_filter.mpr ⟨hj,h₁⟩)
    refine mem_iUnion₂.mpr ⟨k,(Finset.mem_filter.mp hk).1,stage_anti _ _ _ hkj hp,
      ⟨previous_le h₀.le ?_,(Finset.mem_filter.mp hk).2⟩,h₀⟩
    intro i hi hl
    exact le_of_not_gt fun ht => hl.not_ge (K.min'_le _ (Finset.mem_filter.mpr ⟨hi,ht⟩))
  · intro ha
    obtain ⟨j,hj,hp,⟨_,ht⟩,h₀⟩ := mem_iUnion₂.mp ha
    exact mem_iUnion₂.mpr ⟨j,hj,hp,h₀,ht⟩

theorem slab_duration (a b : ℝ) (ha : 0 ≤ a) :
    volume.real (Ico a b ∩ Ioi 0) = max (b-a) 0 := by
  have he : Ioo a b =ᵐ[volume] Ico a b ∩ Ioi 0 := by
    filter_upwards [Ioo_ae_eq_Ico (a := a) (b := b) (μ := volume)] with t ht
    exact propext ⟨fun h => ⟨ht.mp h,ha.trans_lt h.1⟩,fun h => ht.mpr h.1⟩
  rw [← measureReal_congr he,volume_real_Ioo]

theorem interval_mass (z R) (J : Finset (Fin n)) (q : RowT n) (j) :
    base.real (intervalSlab z R J q j) =
      poseMeasure.real (stage z R (coords z q) j) * increment J q j := by
  rw [intervalSlab,split_base,measureReal_prod_prod,times,measureReal_def (μ := volume.restrict _),
    Measure.restrict_apply (measurableSet_Ico.inter measurableSet_Ioi),
    inter_assoc,inter_self,← measureReal_def,slab_duration _ _ (previous_nn _ _ _)]
  rfl

theorem increment_product (z R) (J : Finset (Fin n)) (q : RowT n) :
    ENNReal.ofReal (exp (-base.real (unionSlabs z R J q))) =
      ∏ j ∈ J, ENNReal.ofReal (exp (-(poseMeasure.real (stage z R (coords z q) j) *
        increment J q j))) := by
  have hf (j) (hj : j ∈ J) : base (intervalSlab z R J q j) ≠ ⊤ :=
    measure_ne_top_of_subset (subset_iUnion₂ (s := fun i _ => intervalSlab z R J q i) j hj)
      ((intervals_union z R J q) ▸ slabs_finite z R J q)
  rw [intervals_union,measureReal_biUnion_finset (intervals_disjoint z R J q)
    (fun _ _ => (stage_meas _ _ _ _).prod (measurableSet_Ico.inter measurableSet_Ioi)) hf,
    ← Finset.sum_neg_distrib,exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le)]
  exact Finset.prod_congr rfl fun j _ => by rw [interval_mass]

end RsaFormal.ForceFront.DiskDecision
