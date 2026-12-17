import SoftShelteringPoissonRain.Saturation.Factorial

/-! # Almost sure finite depth simultaneously over the entire spacetime rain -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

open Filter
variable {Ω : Set Pose} {X B : Sky} {S : Scene} {p : Atom} {n : ℕ}

def box (k : ℕ) : Sky := Metric.closedBall 0 (k:ℝ)

theorem box_meas (k : ℕ) : MeasurableSet (box k) := measurableSet_closedBall

theorem box_mono : Monotone box :=
  fun _ _ h => Metric.closedBall_subset_closedBall (Nat.cast_le.mpr h)

theorem in_box (p : Atom) : ∃ k, p ∈ box k := by
  obtain ⟨k,hk⟩ := exists_nat_ge ‖p‖
  exact ⟨k,Metric.mem_closedBall.mpr ((dist_zero_right p).trans_le hk)⟩

instance box_finite (μ : Measure Atom) [IsFiniteMeasureOnCompacts μ] (k : ℕ) :
    IsFiniteMeasure (μ.restrict (box k)) :=
  isFiniteMeasure_restrict.mpr Metric.isBounded_closedBall.measure_lt_top.ne

theorem atomless_time (t : ℝ) :
    ambient (Prod.snd ⁻¹' {t}) = 0 := by
  have he : (Prod.snd ⁻¹' {t} : Sky) = univ ×ˢ {t} := by ext; simp
  rw [he,ambient,Measure.prod_prod,measure_singleton,mul_zero]

theorem distinct (Ω : Set Pose) : ∀ᵐ ω ∂law Ω, Distinct (raw ω) := by
  have h (k) : ∀ᵐ ω ∂law Ω, Distinct (raw (cut (box k) ω)) := by
    refine window_ae _ (box_meas k) distinct_meas ?_
    let μ := (intensity Ω).restrict (box k)
    have ht (t) : μ (Prod.snd ⁻¹' {t}) = 0 :=
      le_bot_iff.mp ((show μ ≤ ambient from Measure.restrict_le_self.trans
        Measure.restrict_le_self) _ |>.trans_eq (atomless_time t))
    have he : ∀ᵐ x ∂process μ, Function.Injective (Prod.snd ∘ x.2) := by
      rw [process_eq]
      exact Measure.ae_smul_measure (tables_distinct _ measurable_snd ht) _
    filter_upwards [he] with a ha
    rw [raw_tag]
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hij
    rw [ha hij]
  filter_upwards [ae_all_iff.mpr h] with ω hω
  intro p hp q hq he
  obtain ⟨i,hi⟩ := in_box p
  obtain ⟨j,hj⟩ := in_box q
  have hs := hω (max i j)
  rw [raw_cut] at hs
  exact hs ⟨hp,box_mono (le_max_left _ _) hi⟩ ⟨hq,box_mono (le_max_right _ _) hj⟩ he

theorem chain_box (h : chain S X n p) : ∃ k, chain S (X ∩ box k) n p := by
  induction n generalizing p with
  | zero => exact ⟨0,trivial⟩
  | succ n ih =>
    obtain ⟨q,hq,hp,hc⟩ := h
    obtain ⟨i,hi⟩ := in_box q
    obtain ⟨j,hj⟩ := ih hc
    exact ⟨max i j,q,⟨hq,box_mono (le_max_left _ _) hi⟩,hp,
      chain_mono (inter_subset_inter_right _ (box_mono (le_max_right _ _))) hj⟩

theorem reaches_iff (S : Scene) (X B : Sky) (n : ℕ) :
    reaches S X B n ↔ ∃ k, reaches S (X ∩ box k) B n := by
  constructor
  · rintro ⟨p,hp,hb,hc⟩
    obtain ⟨i,hi⟩ := in_box p
    obtain ⟨j,hj⟩ := chain_box hc
    exact ⟨max i j,p,⟨hp,box_mono (le_max_left _ _) hi⟩,hb,
      chain_mono (inter_subset_inter_right _ (box_mono (le_max_right _ _))) hj⟩
  · rintro ⟨_,p,hp,hb,hc⟩
    exact ⟨p,hp.1,hb,chain_mono inter_subset_left hc⟩

theorem depth_bound (S : Scene) (hΩ : MeasurableSet Ω) {T : ℝ}
    (ht : ∀ q ∈ B, q.2 ∈ Icc (0:ℝ) T) (hb : MeasurableSet B) (n : ℕ) :
    law Ω {ω | reaches S (raw ω) B n} ≤ powerCost (shapeE S.K) n T * intensity Ω B := by
  let A (k) := {ω | reaches S (raw ω ∩ box k) B n}
  have hm : Monotone A := by
    rintro i j hij ω ⟨p,⟨hp,h⟩,hb',hc⟩
    exact ⟨p,⟨hp,box_mono hij h⟩,hb',
      chain_mono (inter_subset_inter_right _ (box_mono hij)) hc⟩
  have he : {ω | reaches S (raw ω) B n} = ⋃ k, A k := by
    ext ω
    rw [mem_iUnion]
    exact reaches_iff S _ _ _
  rw [he]
  apply le_of_tendsto (tendsto_measure_iUnion_atTop hm)
  refine Eventually.of_forall fun k => ?_
  let μ := (intensity Ω).restrict (box k)
  have he' : law Ω (A k) = process μ {a | reaches S (pts a) B n} := by
    have h := window_law (intensity Ω) (box_meas k) (reaches_meas S hb n)
    simpa only [preimage_ofPred_eq,raw_cut,raw_tag] using h
  rw [Function.comp_apply,he']
  have hμ : μ ≤ ambient := Measure.restrict_le_self.trans Measure.restrict_le_self
  have hpos : ∀ᵐ q ∂μ, 0 < q.2 := ae_restrict_of_ae
    ((ae_restrict_mem (μ := ambient) (hΩ.prod (measurableSet_Ioi (a := 0)))).mono fun _ h => h.2)
  refine (reach_step S μ hb n).trans ((setLIntegral_mono' hb
    (g := fun _ => powerCost (shapeE S.K) n T) (fun q hq => ?_)).trans ?_)
  · exact (reach_factorial S hμ hpos n q (ht q hq).1).trans (power_mono
      (shape_ceiling S).1.le _ (ht q hq).1 (ht q hq).2)
  · rw [setLIntegral_const]
    exact mul_le_mul_right (Measure.restrict_le_self _) _

theorem bounded_depth (S : Scene) (hΩ : MeasurableSet Ω) {T : ℝ}
    (ht : ∀ q ∈ B, q.2 ∈ Icc (0:ℝ) T) (hb : MeasurableSet B) (hf : intensity Ω B ≠ ∞) :
    ∀ᵐ ω ∂law Ω, ∃ n, ¬ reaches S (raw ω) B n := by
  rw [ae_iff]
  have he : Tendsto (fun n => powerCost (shapeE S.K) n T * intensity Ω B) atTop
      (nhds 0) := by
    simpa only [powerCost,ENNReal.ofReal_zero,zero_mul] using
      ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal
        (Real.summable_pow_div_factorial (shapeE S.K*T)).tendsto_atTop_zero) (.inr hf)
  refine le_bot_iff.mp (ge_of_tendsto he (Eventually.of_forall fun n => ?_))
  refine le_trans (measure_mono ?_) (depth_bound S hΩ ht hb n)
  intro ω h
  exact by_contra fun hn => h ⟨n,hn⟩

theorem causal (S : Scene) (hΩ : MeasurableSet Ω) :
    ∀ᵐ ω ∂law Ω, Causal S (raw ω) := by
  let B (k) := box k ∩ (Prod.snd ⁻¹' Ioi (0:ℝ))
  have ht (k) (p) (hp : p ∈ B k) : p.2 ∈ Icc (0:ℝ) k := by
    have he := Metric.mem_closedBall.mp hp.1
    rw [dist_zero_right,Prod.norm_def,Real.norm_eq_abs] at he
    exact ⟨le_of_lt hp.2,(le_abs_self _).trans (max_le_iff.mp he).2⟩
  have hh (k) := bounded_depth S hΩ (ht k)
    ((box_meas k).inter (measurableSet_Ioi.preimage measurable_snd))
    (measure_ne_top_of_subset inter_subset_left Metric.isBounded_closedBall.measure_lt_top.ne)
  filter_upwards [ae_all_iff.mpr hh,raw_inside hΩ] with ω hw hs
  intro p hp
  obtain ⟨k,hk⟩ := in_box p
  obtain ⟨n,hn⟩ := hw k
  exact ⟨n,fun hc => hn ⟨p,hp,⟨hk,(hs hp).2⟩,hc⟩⟩

end RsaFormal.ForceFront.Saturation
