import SoftShelteringPoissonRain.Positive.Disks.Slabs

/-! # The first outsider removes its whole conflict set from the second column -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

open Real
variable {S : Scene} {C : Set Pose} {Q : Task} {x : RowT 2}

theorem two_stops (S : Scene) (x : RowT 2) (q : Atom) :
    stops S (range x) q ↔ ((x 0).2 ≤ q.2 ∧ q.1 ∈ ban S (x 0).1) ∨
      ((x 1).2 ≤ q.2 ∧ q.1 ∈ ban S (x 1).1) := by
  simp only [stops,exists_range_iff,Fin.exists_fin_two,ban,mem_ofPred_eq]

theorem two_test (S : Scene) (Q : Task) (x : RowT 2) (ht : (x 0).2 < (x 1).2) :
    (Q.next S x).forbidden S ∅ =
      phases (Q.layer S x) (Q.layer S x \ ban S (x 0).1) (x 0).2 (x 1).2 := by
  ext q
  change (q.1 ∈ Q.layer S x ∧ q.2 < (x 1).2 ∧ ¬ stops S (range x) q) ∧
    ¬ stops S ∅ q ↔ _
  rw [two_stops]
  simp only [phases,deadline,mem_union,mem_inter_iff,Set.mem_sdiff,
    mem_prod,mem_Ico,space,mem_preimage,Saturation.earlier,mem_ofPred_eq]
  have h : ¬stops S ∅ q := by simp [stops]
  rcases lt_or_ge q.2 (x 0).2 with he|he
  · simp [he,he.not_ge,he.trans ht,(he.trans ht).not_ge,h]
  · rcases lt_or_ge q.2 (x 1).2 with hv|hv
    · simp [hv,hv.not_ge,h,he,he.not_gt]
    · simp [hv.not_gt,he.not_gt]

theorem missing_tail (ha : Q.A = space C) (ht : (x 0).2 < (x 1).2)
    (hz : poseMeasure (residual S C (range x)) = 0) :
    Q.forbidden S (range x) =ᵐ[base] phases C (C \ ban S (x 0).1) (x 0).2 (x 1).2 := by
  have hh : base (space (residual S C (range x))) = 0 := by
    rw [split_base,show space (residual S C (range x)) = residual S C (range x) ×ˢ univ
      by ext; simp [space],Measure.prod_prod,hz,zero_mul]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hh] with q hq
  apply propext
  change q ∈ Q.A ∧ ¬ stops S (range x) q ↔ _
  rw [ha,two_stops]
  simp only [phases,deadline,mem_union,mem_inter_iff,Set.mem_sdiff,mem_prod,mem_Ico,
    space,mem_preimage,Saturation.earlier,mem_ofPred_eq]
  rcases lt_or_ge q.2 (x 0).2 with he|he
  · simp [he,he.not_ge,(he.trans ht).not_ge]
  · rcases lt_or_ge q.2 (x 1).2 with hv|hv
    · simp [hv,hv.not_ge,he,he.not_gt]
    · have hn : ¬ (q.1 ∈ C ∧ ¬ (q.1 ∈ ban S (x 0).1 ∨ q.1 ∈ ban S (x 1).1)) := by
        rintro ⟨hc,hc'⟩
        apply hq
        refine ⟨hc,?_⟩
        rintro _ ⟨i,rfl⟩ h
        have he : ∀ j, q.1 ∉ ban S (x j).1 := Fin.forall_fin_two.mpr
          ⟨fun h => hc' (.inl h),fun h => hc' (.inr h)⟩
        exact he i h
      simp only [hv,he,he.not_gt,hv.not_gt,true_and]
      tauto

theorem combine (B D H : Set Pose) (hd : MeasurableSet D)
    (hh : MeasurableSet H) (hf : poseMeasure B ≠ ⊤) (hg : poseMeasure D ≠ ⊤)
    (hs : Disjoint B D) (u v : ℝ) :
    noArrival (poseMeasure.real B) u * noArrival (poseMeasure.real (B \ H)) v *
      (noArrival (poseMeasure.real D) u * noArrival (poseMeasure.real (D \ H)) v) =
    noArrival (poseMeasure.real (B ∪ D)) u *
      noArrival (poseMeasure.real ((B ∪ D) \ H)) v := by
  have hd' := hs.mono (sdiff_subset (t := H)) (sdiff_subset (t := H))
  rw [union_sdiff_distrib,measureReal_union hs hd hf hg,
    measureReal_union hd' (hd.diff hh) (measure_ne_top_of_subset sdiff_subset hf)
      (measure_ne_top_of_subset sdiff_subset hg)]
  unfold noArrival
  simp only [add_mul,neg_add,exp_add,ENNReal.ofReal_mul (exp_pos _).le]
  ac_rfl

theorem miss_cost (hv : Q.Valid) (ha : Q.A = space C) (hp : Q.plain)
    (hc : MeasurableSet C) (hf : poseMeasure C ≠ ⊤) (hb : Q.Borel) (hw : Bornology.IsBounded Q.V)
    (hs : 0 < (x 0).2) (ht : (x 0).2 < (x 1).2)
    (hz : poseMeasure (residual S C (range x)) = 0) :
    Q.weight S (range x) * (Q.next S x).weight S ∅ =
      spread (poseMeasure.real (C ∪ Q.layer S x))
        (poseMeasure.real ((C ∪ Q.layer S x) \ ban S (x 0).1)) (x 0).2 (x 1).2 := by
  have hl : MeasurableSet (Q.layer S x) :=
    hb.localSet.union (hb.domain.inter (Measurable.exists fun i =>
      (ban_meas S (x i).1).mem).setOf)
  have hh := layer_finite (Q := Q) S hw.measure_lt_top.ne x
  have hdis : Disjoint C (Q.layer S x) :=
    Set.disjoint_left.mpr fun p h hh => hv.sep (p,0) (ha.symm ▸ (show (p,0) ∈ space C from h))
      (Task.layer_sub hv S x hh)
  rw [Task.weight,Task.weight,ite_eq_left (show Q.asks (range x) from .inl hp),
    ite_eq_left (show (Q.next S x).asks ∅ from .inl trivial),Task.price,Task.price,
    measure_congr (missing_tail ha ht hz),two_test _ _ _ ht,
    phase_decay (hc.diff (ban_meas S _)) hf (measure_ne_top_of_subset sdiff_subset hf) hs ht,
    phase_decay (hl.diff (ban_meas S _)) hh (measure_ne_top_of_subset sdiff_subset hh) hs ht,
    spread,ite_eq_left ht]
  exact combine _ _ _ hl (ban_meas _ _) hf hh hdis _ _

end RsaFormal.ForceFront.Positive
