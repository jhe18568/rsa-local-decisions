import SoftShelteringPoissonRain.DiskDecision.OuterTimes

/-! # The triangular map from inner waiting increments to ordered arrival stamps -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {n : ℕ} {J : Finset (Fin n)} {u : Fin n → ℝ} {j : Fin n}

def elapsedMatrix (J : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun j i => if j ∈ J then if i ∈ J ∧ i ≤ j then 1 else 0
    else if i = j then 1 else 0)

def elapsed (J : Finset (Fin n)) := ⇑(Matrix.toLin' (elapsedMatrix J))

theorem elapsed_det (J : Finset (Fin n)) : (elapsedMatrix J).det = 1 := by
  have h : (elapsedMatrix J).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [elapsedMatrix,hij.not_ge,hij.ne']
  rw [Matrix.det_of_isLowerTriangular _ h]
  apply Finset.prod_eq_one
  intro i _
  by_cases hi : i ∈ J <;> simp [elapsedMatrix,hi]

theorem elapsed_volume (J : Finset (Fin n)) :
    MeasurePreserving (elapsed J) volume volume := by
  refine ⟨(Matrix.toLin' (elapsedMatrix J)).continuous_of_finiteDimensional.measurable,?_⟩
  have h := Real.map_matrix_volume_pi_eq_smul_volume_pi
    (show (elapsedMatrix J).det ≠ 0 by rw [elapsed_det]; exact one_ne_zero)
  rwa [elapsed_det,inv_one,abs_one,ENNReal.ofReal_one,one_smul] at h

theorem elapsed_embedding (J : Finset (Fin n)) : MeasurableEmbedding (elapsed J) := by
  refine (elapsed_volume J).measurable.measurableEmbedding ?_
  rw [show elapsed J = (elapsedMatrix J).mulVec from funext fun x => Matrix.toLin'_apply _ x]
  exact Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
    (by rw [elapsed_det]; exact isUnit_one))

theorem elapsed_outer (hj : j ∉ J) (u : Fin n → ℝ) : elapsed J u j = u j := by
  simp [elapsed,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,elapsedMatrix,hj]

theorem elapsed_inner (hj : j ∈ J) (u : Fin n → ℝ) :
    elapsed J u j = ∑ i ∈ J with i ≤ j, u i := by
  have he : J.filter (· ≤ j) = Finset.univ.filter (fun i => i ∈ J ∧ i ≤ j) := by
    ext; simp
  rw [he,Finset.sum_filter]
  simp [elapsed,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,elapsedMatrix,hj,ite_mul]

theorem elapsed_add (hj : j ∈ J) (u : Fin n → ℝ) :
    elapsed J u j = u j + ∑ i ∈ J with i < j, u i := by
  have he : J.filter (· ≤ j) = insert j (J.filter (· < j)) := by
    ext k
    simp only [Finset.mem_insert,Finset.mem_filter]
    grind
  rw [elapsed_inner hj,he,Finset.sum_insert (by simp)]

def positiveTimes (n : ℕ) := {u : Fin n → ℝ | ∀ i, 0 < u i}
def orderedTimes (J : Finset (Fin n)) :=
  {t ∈ positiveTimes n | StrictMonoOn t (↑J : Set (Fin n))}

theorem elapsed_ordered (hu : u ∈ positiveTimes n) (J : Finset (Fin n)) :
    elapsed J u ∈ orderedTimes J := by
  constructor
  · intro i
    by_cases hi : i ∈ J
    · rw [elapsed_add hi]
      exact add_pos_of_pos_of_nonneg (hu i) (Finset.sum_nonneg fun j _ => (hu j).le)
    · rw [elapsed_outer hi]; exact hu i
  · intro i hi j hj hij
    rw [elapsed_inner hi,elapsed_add hj]
    refine lt_add_of_pos_of_le (hu j) (Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun k _ _ => (hu k).le))
    exact Finset.monotone_filter_right _ (fun _ _ h => lt_of_le_of_lt h hij)

theorem previous_sum (_hj : j ∈ J) (ht : elapsed J u ∈ orderedTimes J)
    {q : RowT n} (hq : stamps q = elapsed J u) :
    previous J q j = ∑ i ∈ J with i < j, u i := by
  let L := J.filter (· < j)
  rcases L.eq_empty_or_nonempty with he|he
  · change _ = ∑ i ∈ L, u i
    rw [he,Finset.sum_empty]
    exact le_antisymm (previous_le le_rfl fun k hk h => (Finset.notMem_empty k
      (he ▸ (show k ∈ L from Finset.mem_filter.mpr ⟨hk,h⟩))).elim) (previous_nn _ _ _)
  let k := L.max' he
  have hk : k ∈ L := L.max'_mem he
  obtain ⟨hk₁,hk₂⟩ := Finset.mem_filter.mp hk
  have hk' : ∀ i ∈ J, i < j → i ≤ k := fun i hi h =>
    L.le_max' i (Finset.mem_filter.mpr ⟨hi,h⟩)
  have hl : L = J.filter (· ≤ k) := by
    ext i
    simp only [L,Finset.mem_filter]
    exact and_congr_right fun hi => ⟨hk' i hi,fun h => h.trans_lt hk₂⟩
  change _ = ∑ i ∈ L, u i
  rw [hl,← elapsed_inner hk₁]
  apply le_antisymm (previous_le (ht.1 _).le ?_)
  · rw [← hq]; exact previous_ge hk₁ hk₂ q
  · intro i hi h
    change stamps q i ≤ _
    rw [hq]
    exact ht.2.monotoneOn hi hk₁ (hk' i hi h)

theorem elapsed_preimage (J : Finset (Fin n)) :
    elapsed J ⁻¹' orderedTimes J = positiveTimes n := by
  ext u
  refine ⟨fun h j => ?_,fun hu => elapsed_ordered hu J⟩
  change elapsed J u ∈ orderedTimes J at h
  by_cases hj : j ∈ J
  · let q : RowT n := fun k => (0,elapsed J u k)
    have hk : stamps q = elapsed J u := rfl
    have hp : previous J q j < elapsed J u j :=
      previous_lt (q := q) (h.1 j) (fun i hi h' => h.2 hi hj h')
    rw [previous_sum hj h hk,elapsed_add hj] at hp
    exact pos_of_lt_add_left hp
  · rw [← elapsed_outer hj u]
    exact h.1 _

theorem positiveTimes_meas (n) : MeasurableSet (positiveTimes n) :=
  (Measurable.forall fun i => (measurableSet_lt measurable_const
    (measurable_pi_apply i)).mem).setOf

theorem orderedTimes_meas (J : Finset (Fin n)) : MeasurableSet (orderedTimes J) := by
  refine (positiveTimes_meas n).inter ?_
  have he : Measurable fun t : Fin n → ℝ =>
      ∀ i ∈ J, ∀ j ∈ J, i < j → t i < t j :=
    Measurable.forall fun i => Measurable.forall fun _ =>
      Measurable.forall fun j => Measurable.forall fun _ => measurable_const.imp
        (measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)).mem
  exact he.setOf

theorem times_eq (n) : iidArray times n = volume.restrict (positiveTimes n) := by
  have he : positiveTimes n = univ.pi (fun _ : Fin n => Ioi (0:ℝ)) := by
    ext x; simp [positiveTimes]
  rw [he,volume_pi,Measure.restrict_pi_pi]

theorem elapsed_preserving (J : Finset (Fin n)) :
    MeasurePreserving (elapsed J) (iidArray times n)
      ((iidArray times n).restrict (orderedTimes J)) := by
  have he := (elapsed_volume J).restrict_preimage (orderedTimes_meas J)
  rw [elapsed_preimage] at he
  rw [times_eq,Measure.restrict_restrict (orderedTimes_meas J),
    inter_eq_self_of_subset_left (show orderedTimes J ⊆ positiveTimes n from fun _ h => h.1)]
  exact he

theorem elapsed_increment (hu : u ∈ positiveTimes n) (hj : j ∈ J)
    {q : RowT n} (hq : stamps q = elapsed J u) : increment J q j = u j := by
  have ht := elapsed_ordered hu J
  rw [increment,previous_sum hj ht hq,show (q j).2 = elapsed J u j from congrFun hq _,
    elapsed_add hj,add_sub_cancel_right,max_eq_left (hu j).le]

end RsaFormal.ForceFront.DiskDecision
