import SoftShelteringPoissonRain.Saturation.Observation

/-! # Time cuts and the future rain on a bounded pose set -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

open SoftSheltering Filter

variable {S : Scene} {Ω B : Set Pose} {t s : ℝ} {X Y : Sky}

abbrev old (Ω : Set Pose) (t : ℝ) := spray ((intensity Ω).restrict (earlier t))
abbrev fresh (Ω : Set Pose) (t : ℝ) := spray ((intensity Ω).restrict (earlier t)ᶜ)

def Ordered (t : ℝ) (X Y : Sky) := X ⊆ earlier t ∧ Y ⊆ (earlier t)ᶜ

theorem Ordered.past_eq (h : Ordered t X Y) : past t (X ∪ Y) = X := by
  rw [past,union_inter_distrib_right,inter_eq_self_of_subset_left h.1,
    Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_left.mpr (show ∀ ⦃p⦄, p ∈ Y → p ∉ earlier t from fun _ hp => h.2 hp)),union_empty]

theorem Ordered.winners (ho : Ordered t X Y) (h : Causal S (X ∪ Y)) :
    winnersAt S X = winnersAt S (X ∪ Y) ∩ earlier t := by
  rw [← winners_past h,ho.past_eq]

theorem old_support (Ω : Set Pose) (t : ℝ) : ∀ᵐ x ∂old Ω t, raw x ⊆ earlier t :=
  supported (earlier_meas t) (ae_restrict_mem (earlier_meas t))

theorem fresh_support (Ω : Set Pose) (t : ℝ) : ∀ᵐ y ∂fresh Ω t, raw y ⊆ (earlier t)ᶜ :=
  supported (earlier_meas t).compl (ae_restrict_mem (earlier_meas t).compl)

theorem old_regular (S : Scene) (hΩ : MeasurableSet Ω) (t : ℝ) :
    ∀ᵐ x ∂old Ω t, RegularRain S Ω (raw x) := by
  unfold old
  rw [← (cut_law_raw (intensity Ω) (earlier_meas t)).map_eq,
    ae_map_iff (p := fun x => RegularRain S Ω (raw x)) (cut_meas (earlier_meas t)).aemeasurable
      (regular_meas S hΩ)]
  filter_upwards [regular S hΩ] with ω hw
  rw [raw_cut]
  exact hw.sub inter_subset_left

theorem full_ae (t : ℝ) {P : Sky → Prop} (hm : MeasurableSet {ω | P (raw ω)})
    (hp : ∀ᵐ ω ∂law Ω, P (raw ω)) :
    ∀ᵐ x ∂old Ω t, ∀ᵐ y ∂fresh Ω t, P (raw x ∪ raw y) := by
  simpa only [raw_paste] using recombine_ae (intensity Ω) (earlier_meas t) hm hp

theorem split_ae (t : ℝ) {P : Sky → Prop} (hm : MeasurableSet {ω | P (raw ω)})
    (hp : ∀ᵐ x ∂old Ω t, ∀ᵐ y ∂fresh Ω t, P (raw x ∪ raw y)) :
    ∀ᵐ ω ∂law Ω, P (raw ω) := by
  have hh : ∀ᵐ z ∂(old Ω t).prod (fresh Ω t), P (raw (paste z.1 z.2)) := by
    apply (Measure.ae_prod_iff_ae_ae (p := fun z : Sample × Sample =>
      P (raw (paste z.1 z.2))) (hm.preimage paste_meas)).mpr
    simpa only [raw_paste] using hp
  have he := (separate_law (intensity Ω) (earlier_meas t)).quasiMeasurePreserving.ae hh
  simpa only [separate,paste_separate] using he

theorem local_measure (h : B ⊆ S.F) : S.window.μ B = poseMeasure B := by
  change poseMeasure.restrict S.F B = _
  rw [Measure.restrict_apply' S.borel,inter_eq_self_of_subset_left h]

theorem slab {C : Set Pose} (hc : C ⊆ Ω) (ht : 0 ≤ t) (s : ℝ) :
    ((intensity Ω).restrict (earlier t)ᶜ).restrict (C ×ˢ Ioo t s) =
      ambient.restrict (C ×ˢ Ioo t s) := by
  rw [Measure.restrict_restrict_of_subset (show C ×ˢ Ioo t s ⊆ (earlier t)ᶜ from
    fun _ h hh => h.2.1.not_gt hh),intensity,Measure.restrict_restrict_of_subset]
  exact fun _ h => ⟨hc h.1,ht.trans_lt h.2.1⟩

theorem slab_finite (hb : Bornology.IsBounded B) (s t : ℝ) :
    IsFiniteMeasure (ambient.restrict (B ×ˢ Ioo t s)) :=
  isFiniteMeasure_restrict.mpr (hb.prod (isCompact_Icc.isBounded.subset Ioo_subset_Icc_self)).measure_lt_top.ne

theorem no_hits_null (μ : Measure Atom) [IsFiniteMeasureOnCompacts μ] (h : μ ≤ ambient)
    (hm : MeasurableSet B) (hb : poseMeasure B = 0) :
    ∀ᵐ ω ∂spray μ, ∀ p ∈ raw ω, p.1 ∉ B := by
  have hz : μ (Prod.fst ⁻¹' B) = 0 := by
    have he : (Prod.fst ⁻¹' B : Sky) = B ×ˢ univ := by ext; simp
    exact le_bot_iff.mp ((h _).trans_eq (by rw [he,ambient,Measure.prod_prod,hb,zero_mul]; rfl))
  have hs : ∀ᵐ p ∂μ, p ∈ (Prod.fst ⁻¹' B)ᶜ := by
    rw [ae_iff]
    change μ ((Prod.fst ⁻¹' B)ᶜᶜ) = 0
    rwa [compl_compl]
  exact supported (hm.preimage measurable_fst).compl hs

end RsaFormal.ForceFront.Saturation
