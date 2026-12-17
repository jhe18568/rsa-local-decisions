import SoftShelteringPoissonRain.DiskDecision.WeightedInsert
import SoftShelteringPoissonRain.DiskDecision.MeasuredCircle

/-! # Canonical complete comparison tables with their own last winner -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {n : ℕ} {i : ℕ} {z : Point} {X : Sky} {q q' : RowT n} {y : Fin n}

def prefixRows (z : Point) (i : ℕ) (y : Fin n) : Rule n := fun q X =>
  (∀ j, 0 < (q j).2) ∧ StrictMono (comparisonKey z i ∘ q) ∧
    range q = cohort z X (q y) i

theorem prefixRows_unique (hd : Distinct X) (ha : prefixRows z i y q X)
    (hb : prefixRows z i y q' X) : q = q' := by
  have hf : range q = range q' := by
    have hn : (range q).ncard = (range q').ncard := by
      rw [Set.ncard_range_of_injective ha.2.1.injective.of_comp,
        Set.ncard_range_of_injective hb.2.1.injective.of_comp]
    have hle {p p' : Atom} (h : p.2 ≤ p'.2) : cohort z X p i ⊆ cohort z X p' i :=
      fun _ a => ⟨a.1,a.2.1,a.2.2.trans h⟩
    rcases le_total (q y).2 (q' y).2 with h|h
    · exact Set.eq_of_subset_of_ncard_le (ha.2.2.subset.trans
        ((hle h).trans hb.2.2.symm.subset)) hn.ge
    · exact (Set.eq_of_subset_of_ncard_le (hb.2.2.subset.trans
        ((hle h).trans ha.2.2.symm.subset)) hn.le).symm
  have he := (ha.2.1.range_inj_of_wellFoundedLT hb.2.1).mp (by rw [range_comp,range_comp,hf])
  funext j
  have hu : (q j).2 = (q' j).2 := by
    have hg := congrFun he j
    simp only [Function.comp_apply,comparisonKey] at hg
    split_ifs at hg <;> linarith [ha.1 j,hb.1 j]
  exact hd (ha.2.2.subset (mem_range_self j)).1.1.1
    (hb.2.2.subset (mem_range_self j)).1.1.1 hu

theorem comparisonKey_meas (z i) : Measurable (comparisonKey z i) :=
  Measurable.ite ((ball_meas _ _).preimage measurable_fst) measurable_snd measurable_snd.neg

theorem cohort_member {E : Type} [MeasurableSpace E] {ω : E → Sample} {a b : E → Atom}
    (z i) (hω : Measurable ω) (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun e => a e ∈ cohort z (raw (ω e)) (b e) i) := by
  have he (e) : a e ∈ observed z (raw (ω e)) ↔
      a e ∈ winnersAt (arena z) (raw (cut (space plane) (ω e))) := by
    rw [raw_cut]; rfl
  unfold cohort
  simp only [mem_ofPred_eq,he]
  exact (winner_joint z ((cut_meas (plane_meas.preimage measurable_fst)).comp hω) ha).and
    (((ball_meas _ _).mem.comp ha.fst).and (measurableSet_le ha.snd hb.snd).mem)

theorem prefixRows_borel (z i) (y : Fin n) : (prefixRows z i y).Borel := by
  let E := RowT n × Sample
  have hq (j) : Measurable (fun u : E => u.1 j) := (measurable_pi_apply j).comp measurable_fst
  have hk (j) := (comparisonKey_meas z i).comp (hq j)
  have ht : Measurable (fun u : E => StrictMono (comparisonKey z i ∘ u.1)) :=
    Measurable.forall fun j => Measurable.forall fun k =>
      measurable_const.imp (measurableSet_lt (hk j) (hk k)).mem
  have he (u : E) : range u.1 = cohort z (raw u.2) (u.1 y) i ↔
      (∀ j, u.1 j ∈ cohort z (raw u.2) (u.1 y) i) ∧
      ∀ p ∈ raw u.2, p ∈ cohort z (raw u.2) (u.1 y) i → ∃ j, u.1 j = p :=
    ⟨fun h => ⟨range_subset_iff.mp h.subset,fun _ _ hp => h.symm.subset hp⟩,
      fun h => Subset.antisymm (range_subset_iff.mpr h.1) (fun _ hp => h.2 _ hp.1.1.1 hp)⟩
  unfold Rule.Borel prefixRows
  simp_rw [he]
  exact (Measurable.forall fun j => (measurableSet_lt measurable_const (hq j).snd).mem).and
    (ht.and ((Measurable.forall fun j => cohort_member z i measurable_snd (hq j) (hq y)).and
      (all_marks measurable_snd (P := fun (u : E) p => p ∈ cohort z (raw u.2) (u.1 y) i →
        ∃ j, u.1 j = p)
        ((cohort_member z i measurable_fst.snd measurable_snd
          ((hq y).comp measurable_fst)).imp (Measurable.exists fun j =>
            (measurableSet_eq_fun ((hq j).comp measurable_fst) measurable_snd).mem)))))

theorem prefixRows_canonical (z i) (y : Fin n) : Canonical (prefixRows z i y) :=
  ⟨prefixRows_borel _ _ _,fun _ _ h => h.2.1.injective.of_comp,
    fun _ h _ _ _ _ ha hb => prefixRows_unique h ha hb⟩

theorem canonical_order (ha : prefixRows z i y q X) :
    StrictMonoOn (stamps q) (↑(innerList z i q) : Set (Fin n)) := by
  intro j hj k hk he
  have h := ha.2.1 he
  simp only [Function.comp_apply,comparisonKey,ite_eq_left (Finset.mem_filter.mp hj).2,
    ite_eq_left (Finset.mem_filter.mp hk).2] at h
  exact h

end RsaFormal.ForceFront.DiskDecision
