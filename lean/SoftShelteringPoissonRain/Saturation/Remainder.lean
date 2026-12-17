import SoftShelteringPoissonRain.Saturation.Conditional

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

namespace Zone
variable {S : Scene} (Z : Zone S) {Y U : State} {n : ℕ}

variable {Ω : Set Pose} {X Y : Sky} {t : ℝ}

theorem new_in_V (he : Z.Encloses Ω) (h : RegularRain S Ω X)
    {y : Sample} {p : Atom}
    (hp : p ∈ winnersAt S (raw y ∩ legalFuture S (positions S X))) (hc : p.1 ∈ Z.C) :
    p.1 ∈ Z.V (seen S X) :=
  ⟨hc,(legalFuture_iff (he.2.mono subset_union_left) h hc (Z.sub hc) (p := p)).mp hp.1.2⟩

theorem chance_zero (he : Z.Encloses Ω) (h : RegularRain S Ω X)
    (hv : Z.v (seen S X) = 0) (t : ℝ) :
    Z.chance Ω t (positions S X) = 0 := by
  have hz : SoftSheltering.poseMeasure (Z.V (seen S X)) = 0 :=
    (local_measure (inter_subset_left.trans Z.sub)).symm.trans hv
  rw [chance,measureReal_def,show fresh Ω t (Z.next (positions S X)) = 0 from ?_,ENNReal.toReal_zero]
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [fresh_null Ω t (Z.V_meas _) hz] with y hy
  rintro ⟨p,hp,hc⟩
  exact hy p hp.1.1 (Z.new_in_V he h hp hc)

theorem no_later_meas (u : ℝ) :
    MeasurableSet {ω | Z.v (seen S (past u (raw ω))) = 0 → ¬ Z.laterHit u (raw ω)} := by
  have hm : MeasurableSet {ω | Z.v (seen S (past u (raw ω))) = 0} := by
    have h := seen_meas S (B := {U | Z.v U = 0}) (measurableSet_eq_fun Z.v_meas measurable_const)
    simpa only [preimage_ofPred_eq,raw_cut,past,mem_ofPred_eq] using h.preimage (cut_meas (earlier_meas u))
  exact (hm.mem.imp (Z.later_meas u).not).setOf

theorem null_restart (he : Z.Encloses Ω) (u : ℝ) (B : Sky) (hb : B ⊆ earlier u) :
    ∀ᵐ y ∂fresh Ω u, RegularRain S Ω (B ∪ raw y) →
      Z.v (seen S (past u (B ∪ raw y))) = 0 → ¬ Z.laterHit u (B ∪ raw y) := by
  by_cases hB : RegularRain S Ω B ∧ Z.v (seen S B) = 0
  · have h₀ := Z.chance_zero he hB.1 hB.2 u
    rw [chance,measureReal_eq_zero_iff,measure_eq_zero_iff_ae_notMem] at h₀
    filter_upwards [h₀,fresh_support Ω u] with y hy hf
    exact fun h _ hn => hy ((Z.next_iff ⟨hb,hf⟩ h.1).mpr hn)
  · filter_upwards [fresh_support Ω u] with y hy
    rw [(show Ordered u B (raw y) from ⟨hb,hy⟩).past_eq]
    exact fun h hz => (hB ⟨h.sub subset_union_left,hz⟩).elim

/-- This a.s. implication is applied only at deterministic cuts, in
particular after the unit slab used to force a blocking family. -/
theorem no_later (hΩ : MeasurableSet Ω) (he : Z.Encloses Ω) (t : ℝ) :
    ∀ᵐ ω ∂law Ω, Z.v (seen S (past t (raw ω))) = 0 → ¬ Z.laterHit t (raw ω) := by
  refine split_ae t (P := fun X => Z.v (seen S (past t X)) = 0 → ¬ Z.laterHit t X)
    (Z.no_later_meas t) ?_
  filter_upwards [old_support Ω t,
    full_ae t (P := RegularRain S Ω) (regular_meas S hΩ) (regular S hΩ)] with x hx hu
  filter_upwards [hu,Z.null_restart he t _ hx] with y h hy
  exact hy h

theorem increment_disjoint (h : RegularRain S Ω X)
    (hi : struck S Z.C (past t X)) (hl : Z.laterHit t X) : False := by
  obtain ⟨p,hp,hc⟩ := hi
  obtain ⟨q,hq,ht,hd⟩ := hl
  rw [winners_past h.1] at hp
  have hn : p ≠ q := fun e => ht.not_gt (e ▸ (show p.2 < t from hp.2))
  exact winners_compatible h.1 h.2.1 hp.1 hq hn (Z.clique _ hc _ hd)

theorem θ_probability (hΩ : MeasurableSet Ω) (t : ℝ) :
    Z.θ Ω t = (law Ω).real {ω | struck S Z.C (past t (raw ω))} := by
  rw [θ,now,expect_event _ _ Z.I_meas]
  have he : (old Ω t).real {x | seen S (raw x) ∈ Z.I} =
      (old Ω t).real {x | struck S Z.C (raw x)} :=
    measureReal_congr ((old_regular S hΩ t).mono fun _ h => propext (Z.hit_seen h))
  rw [he,measureReal_def,old,← (cut_law_raw (intensity Ω) (earlier_meas t)).measure_preimage
    (struck_meas S Z.meas).nullMeasurableSet]
  simp only [preimage_ofPred_eq,raw_cut,past,law,measureReal_def]

theorem increment (hΩ : MeasurableSet Ω) (t : ℝ) :
    Z.terminal Ω - Z.θ Ω t =
      ∫ x, Z.chance Ω t (positions S (raw x)) ∂old Ω t := by
  let A := {ω | struck S Z.C (past t (raw ω))}
  let B := {ω | Z.laterHit t (raw ω)} \ A
  have ha : MeasurableSet A := by
    simpa only [preimage_ofPred_eq,raw_cut,past,A] using
      (struck_meas S Z.meas).preimage (cut_meas (earlier_meas t))
  have he : {ω | struck S Z.C (raw ω)} =ᵐ[law Ω] A ∪ B := by
    filter_upwards [causal S hΩ] with ω h
    apply propext
    simp only [A,B,mem_union,mem_sdiff,mem_ofPred_eq,Z.future_iff t h]
    tauto
  have hb : B =ᵐ[law Ω] {ω | Z.laterHit t (raw ω)} := by
    filter_upwards [regular S hΩ] with ω h
    exact propext ⟨fun e => e.1,fun e => ⟨e,fun h' => Z.increment_disjoint h h' e⟩⟩
  have hc := Z.conditional hΩ t MeasurableSet.univ
  simp only [mem_univ,true_and,Measure.restrict_univ] at hc
  rw [Z.terminal_probability hΩ,Z.θ_probability hΩ,measureReal_congr he,
    measureReal_union (disjoint_sdiff_right) ((Z.later_meas t).setOf.diff ha),
    measureReal_congr hb,hc,add_sub_cancel_left]

theorem chance_int (Ω : Set Pose) (t : ℝ) :
    Integrable (fun x => Z.chance Ω t (positions S (raw x))) (old Ω t) :=
  bounded_integrable (Z.chance_meas _ _) fun _ => Z.chance_bounds _ _ _


theorem remainder (hΩ : MeasurableSet Ω) (he : Z.Encloses Ω) :
    (∀ t, Z.terminal Ω - Z.θ Ω t ∈ Icc 0 (Z.live Ω t)) ∧
    Filter.Tendsto (Z.live Ω) Filter.atTop (nhds 0) := by
  refine ⟨fun t => ?_,Z.live_limit hΩ he⟩
  rw [Z.increment hΩ t]
  refine ⟨integral_nonneg fun _ => (Z.chance_bounds _ _ _).1,
    integral_mono_ae (Z.chance_int _ _) (read_int S (old Ω t)
      (event_unit (open_meas S Z.meas))) ?_⟩
  filter_upwards [old_regular S hΩ t] with x hx
  by_cases hv : 0 < Z.v (seen S (raw x))
  · rw [event,indicator_of_mem (show seen _ _ ∈ openSet S Z.C from hv)]
    exact (Z.chance_bounds _ _ _).2
  · rw [Z.chance_zero he hx (nonpos_iff_eq_zero.mp (not_lt.mp hv))]
    exact ((event_unit (open_meas S Z.meas)).2 _).1

end Zone
end RsaFormal.ForceFront.Saturation
