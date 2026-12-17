import SoftShelteringPoissonRain.Saturation.Block

/-! # Product-null blocks cannot be selected, even over an infinite future -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

open Filter

theorem fresh_strict (Ω : Set Pose) (t : ℝ) :
    ∀ᵐ y ∂fresh Ω t, ∀ q ∈ raw y, t < q.2 := by
  have he : ((intensity Ω).restrict (earlier t)ᶜ) (Prod.snd ⁻¹' {t}) = 0 :=
    le_bot_iff.mp ((show (intensity Ω).restrict (earlier t)ᶜ ≤ ambient from
      Measure.restrict_le_self.trans Measure.restrict_le_self) _ |>.trans_eq (atomless_time t))
  refine supported (D := Prod.snd ⁻¹' Ioi t) (measurableSet_Ioi.preimage measurable_snd) ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp he,
    ae_restrict_mem (μ := intensity Ω) (earlier_meas t).compl] with q h ht
  exact lt_of_le_of_ne (le_of_not_gt (show ¬ q.2 < t from ht)) (Ne.symm (show q.2 ≠ t from h))

namespace Zone
variable {S : Scene} (Z : Zone S) {Ω : Set Pose} {Y : State} {t : ℝ}

theorem all_J_zero (hg : Y ∈ Z.G) (n : ℕ) : Z.J Y n = 0 := by
  cases n with
  | zero =>
    have he : Z.witness Y 0 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have h : cfg ⟨0,x⟩ = ∅ := by ext; simp [cfg_mem]
      exact hg.1.ne' (by simpa only [h,Finset.union_empty] using hx.2.2)
    rw [J,he,measure_empty]
  | succ n =>
    exact nonpos_iff_eq_zero.mp (not_lt.mp (fun h => hg.2 ⟨_,Nat.succ_pos _,h⟩))

theorem null_block_tables (hg : Y ∈ Z.G) (t u : ℝ) :
    tables (Z.slabLaw t u) {a | Z.block Y (pts a)} = 0 := by
  let A := {a : Rain | (fun i => (a.2 i).1) ∈ Z.witness Y a.1}
  have ha : MeasurableSet A := by
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro n
    have hm : Measurable (fun v : Row Pose n => fun i => (v i).1) :=
      Measurable.of_eval fun i => (measurable_pi_apply i).fst
    exact (Z.witness_meas Y n).preimage hm
  have hz : tables (Z.slabLaw t u) A = 0 := by
    rw [tables,Measure.sum_apply _ ha,ENNReal.tsum_eq_zero]
    intro n
    rw [Measure.smul_apply,Measure.map_apply (measurable_layer n) ha,smul_eq_mul]
    have he := Z.slab_projection t u (Z.witness_meas Y n)
      (fun x hx i => Z.H_in (hx.1 i).1)
    rw [show iidArray S.window.μ n (Z.witness Y n) = 0 from Z.all_J_zero hg n,zero_mul] at he
    exact (congrArg (_ * ·) he).trans (mul_zero _)
  have hn (s : ℝ) : Z.slabLaw t u (Prod.snd ⁻¹' {s}) = 0 :=
    le_bot_iff.mp ((Measure.restrict_le_self _).trans_eq (atomless_time s))
  refine le_bot_iff.mp ((measure_mono_ae (t := A) ?_).trans_eq hz)
  filter_upwards [tables_distinct (Z.slabLaw t u) measurable_snd hn] with a ht
  exact fun h => Z.witness_of_block (x := a.2) (fun _ _ he => ht (congrArg Prod.snd he)) h

/-- Conditional on any past in G, no finite family among the new raw
proposals can furnish even a zero-probability tangency certificate. -/
theorem impossible (he : Z.Encloses Ω) (ht : 0 ≤ t) (hg : Y ∈ Z.G) :
    ∀ᵐ y ∂fresh Ω t, ¬ contains (Z.block Y) (raw y) := by
  have h (k : ℕ) : ∀ᵐ y ∂fresh Ω t, ¬ contains (Z.block Y) (raw y ∩ Z.slabSet t k) := by
    have ha := subset_null (Z.slabLaw t k) (Z.block_meas Y) (Z.null_block_tables hg t k)
    rw [ae_iff] at ha ⊢
    simp only [not_not] at ha ⊢
    exact (Z.slab_transfer he ht k (contains_meas (Z.block_meas Y))).trans ha
  filter_upwards [ae_all_iff.mpr h,fresh_strict Ω t] with y hy hs
  rintro ⟨X,hx,hf,hb⟩
  have he : ∀ᶠ k : ℕ in atTop, ∀ q ∈ X, q.2 < t+k := by
    rw [hf.eventually_all]
    intro q _
    obtain ⟨i,hi⟩ := exists_nat_gt (q.2-t)
    filter_upwards [eventually_ge_atTop i] with j hj
    linarith [show (i:ℝ) ≤ j by exact_mod_cast hj]
  obtain ⟨k,hk⟩ := he.exists
  exact hy k ⟨X,fun q hq => ⟨hx hq,Z.H_in (hb.1 _ hq).1,hs q (hx hq),hk q hq⟩,hf,hb⟩

end Zone
end RsaFormal.ForceFront.Saturation
