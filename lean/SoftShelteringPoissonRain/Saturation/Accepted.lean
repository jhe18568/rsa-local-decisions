import SoftShelteringPoissonRain.Saturation.Fate

/-! # Conditional law on the actual accepted pose arrays, with all clocks forgotten -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

variable {S : Scene} {Ω : Set Pose}

/-- Countably many finite pose arrays. Permutations, the grouping and
the order will not affect the conditional probability. -/
abbrev Configuration := ℕ → CloudP

def members (Y : Configuration) := ⋃ k, range (Y k).2

def configuration (S : Scene) (x : Sample) : Configuration :=
  fun k => poses (seed S x k)

theorem configuration_meas (S : Scene) : Measurable (configuration S) := by
  have he (x : Sample) (k : ℕ) :
      seed S x k = keep {q | chosen S (raw x) q} (x k) := by
    have hh : slots (winnersAt S (raw x)) (x k) = slots {q | chosen S (raw x) q} (x k) := by
      ext i
      have hm : (x k).2 i ∈ raw x := mem_iUnion.mpr ⟨k,i,rfl⟩
      unfold slots
      exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2.2⟩,
        fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm,(Finset.mem_filter.mp h).2⟩⟩
    rw [seed,cut,keep,hh]
    rfl
  have hh := keep_joint (D := fun x => {q | chosen S (raw x) q}) (chosen_meas S).setOf
  apply Measurable.of_eval
  intro k
  simp only [configuration,he]
  exact poses_meas.comp (hh.comp (measurable_id.prodMk (measurable_pi_apply k)))

theorem configuration_eq (S : Scene) (x : Sample) :
    members (configuration S x) = positions S (raw x) := by
  rw [positions,← raw_seed S x]
  ext p
  constructor
  · intro hp
    obtain ⟨k,i,rfl⟩ := mem_iUnion.mp hp
    exact ⟨_,mem_iUnion.mpr ⟨k,i,rfl⟩,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨k,i,rfl⟩ := mem_iUnion.mp hq
    exact mem_iUnion.mpr ⟨k,i,rfl⟩

/-- A measurable encoding used solely for the class of pose readouts.
Every encoded point has time zero and consequently no earlier neighbor. -/
private def code (Y : Configuration) : Sample :=
  fun k => ⟨(Y k).1,fun i => ((Y k).2 i,0)⟩

private theorem code_meas : Measurable code := by
  have hm : Measurable (fun a : CloudP => (⟨a.1,fun i => (a.2 i,0)⟩ : Rain)) :=
    measurable_on_layers fun n => (measurable_layer n).comp (Measurable.of_eval fun i =>
      (measurable_pi_apply i).prodMk measurable_const)
  exact Measurable.of_eval fun k => hm.comp (measurable_pi_apply k)

private theorem code_eq (S : Scene) (Y : Configuration) :
    positions S (raw (code Y)) = members Y := by
  have ht (p) (hp : p ∈ raw (code Y)) : p.2 = 0 := by
    obtain ⟨k,i,rfl⟩ := mem_iUnion.mp hp
    rfl
  have hw : winnersAt S (raw (code Y)) = raw (code Y) := by
    ext p
    refine ⟨And.left,fun hp => ⟨hp,1,?_,?_⟩⟩
    · rintro ⟨q,hq,hc,_⟩
      exact hc.1.ne ((ht q hq).trans (ht p hp).symm)
    · rintro ⟨q,hq,hc,_⟩
      exact hc.1.ne ((ht q hq).trans (ht p hp).symm)
  rw [positions,hw]
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨k,i,rfl⟩ := mem_iUnion.mp hq
    exact mem_iUnion.mpr ⟨k,i,rfl⟩
  · intro hp
    obtain ⟨k,i,rfl⟩ := mem_iUnion.mp hp
    exact ⟨_,mem_iUnion.mpr ⟨k,i,rfl⟩,rfl⟩

theorem Zone.chance_on_poses (Z : Zone S) (Ω : Set Pose) (t : ℝ) :
    Measurable (fun Y : Configuration => Z.chance Ω t (members Y)) := by
  simpa only [Function.comp_def,code_eq] using (Z.chance_meas Ω t).comp code_meas

/-- The test identity with respect to the distribution of the actual
accepted configuration. The right side depends only on its pose set. -/
theorem Zone.conditional_on_poses (Z : Zone S) (hΩ : MeasurableSet Ω) (t : ℝ)
    {A : Set Configuration} (ha : MeasurableSet A) :
    (law Ω).real {ω | configuration S (cut (earlier t) ω) ∈ A ∧ Z.laterHit t (raw ω)} =
      ∫ Y in A, Z.chance Ω t (members Y) ∂(old Ω t).map (configuration S) := by
  rw [setIntegral_map ha (Z.chance_on_poses Ω t).aestronglyMeasurable
    (configuration_meas S).aemeasurable]
  simp_rw [configuration_eq]
  exact Z.conditional hΩ t (ha.preimage (configuration_meas S))

/-- A single deterministic time may be included or excluded. No common
null set over arbitrary real cut times is asserted here. -/
theorem cutoff (Ω : Set Pose) (t : ℝ) :
    ∀ᵐ ω ∂law Ω, past t (raw ω) = {p ∈ raw ω | p.2 ≤ t} := by
  have h : intensity Ω (Prod.snd ⁻¹' {t}) = 0 :=
    le_bot_iff.mp ((Measure.restrict_le_self _).trans_eq (atomless_time t))
  have hm : MeasurableSet (Prod.snd ⁻¹' {t} : Sky) :=
    (measurableSet_singleton _).preimage measurable_snd
  have he : ∀ᵐ p ∂intensity Ω, p ∈ (Prod.snd ⁻¹' {t})ᶜ := measure_eq_zero_iff_ae_notMem.mp h
  filter_upwards [supported hm.compl he] with ω hw
  ext p
  exact and_congr_right fun hp => ⟨fun ht => le_of_lt ht,
    fun ht => ht.lt_of_ne (show p.2 ≠ t from hw hp)⟩

end RsaFormal.ForceFront.Saturation
