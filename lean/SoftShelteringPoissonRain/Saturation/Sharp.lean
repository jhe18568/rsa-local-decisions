import SoftShelteringPoissonRain.Saturation.Fate

/-! # Sharp measurable zero-one certificates given the entire past -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

open Filter
variable {Ω : Set Pose} {S : Scene} {t : ℝ} {A : Set Sample}

theorem prob_one {μ : Measure Sample} [IsProbabilityMeasure μ] (ha : MeasurableSet A) :
    μ.real A = 1 ↔ ∀ᵐ y ∂μ, y ∈ A := by
  rw [ae_iff]
  change μ.real A = 1 ↔ μ Aᶜ = 0
  rw [← measureReal_eq_zero_iff,measureReal_compl ha,probReal_univ,sub_eq_zero,eq_comm]

theorem forecast_iff (Ω : Set Pose) (t : ℝ) (ha : MeasurableSet A)
    {P : Sky → Prop} (hm : MeasurableSet {x | P (raw x)}) :
    (∀ᵐ ω ∂law Ω, cut (earlier t) ω ∈ A → P (raw ω)) ↔
      ∀ᵐ x ∂old Ω t, ∀ᵐ y ∂fresh Ω t, x ∈ A → P (raw x ∪ raw y) := by
  let R := fun z : Sample × Sample => z.1 ∈ A → P (raw (paste z.1 z.2))
  have hr : MeasurableSet {z | R z} :=
    ((ha.mem.comp measurable_fst).imp (hm.mem.comp paste_meas)).setOf
  have h := separate_law (intensity Ω) (earlier_meas t)
  have he : (∀ᵐ z ∂(old Ω t).prod (fresh Ω t), R z) ↔
      ∀ᵐ x ∂old Ω t, ∀ᵐ y ∂fresh Ω t, x ∈ A → P (raw x ∪ raw y) := by
    rw [Measure.ae_prod_iff_ae_ae hr]
    simp only [R,raw_paste]
  rw [← he,old,fresh,← h.map_eq,ae_map_iff h.measurable.aemeasurable hr]
  simp only [R,separate,paste_separate,law]

namespace Zone
variable (Z : Zone S)

theorem prefix_certificates (hΩ : MeasurableSet Ω) (he : Z.Encloses Ω) (ht : 0 ≤ t) :
    ∀ᵐ x ∂old Ω t,
      ((∀ᵐ y ∂fresh Ω t, struck S Z.C (raw x ∪ raw y)) ↔ seen S (raw x) ∈ Z.I ∪ Z.G) ∧
      ((∀ᵐ y ∂fresh Ω t, ¬ struck S Z.C (raw x ∪ raw y)) ↔ seen S (raw x) ∈ Z.L) := by
  filter_upwards [old_support Ω t,old_regular S hΩ t,Z.fate hΩ he ht,
    full_ae t (P := RegularRain S Ω) (regular_meas S hΩ) (regular S hΩ)] with x hx h hf hr
  have hh : ∀ᵐ y ∂fresh Ω t, struck S Z.C (raw x ∪ raw y) ↔
      Z.hit (seen S (raw x)) ∨ y ∈ Z.next (positions S (raw x)) := by
    filter_upwards [hr,fresh_support Ω t] with y hy hs
    exact (restart_hit _ ⟨hx,hs⟩ hy.1).trans (or_congr (Z.hit_seen h).symm Iff.rfl)
  by_cases hi : Z.hit (seen S (raw x))
  · have hp := hh.mono (fun _ hu => hu.mpr (.inl hi))
    refine ⟨iff_of_true hp (.inl hi),iff_of_false ?_ (fun hl => hl.1 hi)⟩
    intro hn
    obtain ⟨_,h',h''⟩ := (hp.and hn).exists
    exact h'' h'
  · have hhit : (∀ᵐ y ∂fresh Ω t, struck S Z.C (raw x ∪ raw y)) ↔
        ∀ᵐ y ∂fresh Ω t, y ∈ Z.next (positions S (raw x)) :=
      ⟨fun h => (h.and hh).mono fun _ h' => (h'.2.mp h'.1).resolve_left hi,
        fun h => (h.and hh).mono fun _ h' => h'.2.mpr (.inr h'.1)⟩
    have hmiss : (∀ᵐ y ∂fresh Ω t, ¬ struck S Z.C (raw x ∪ raw y)) ↔
        ∀ᵐ y ∂fresh Ω t, y ∉ Z.next (positions S (raw x)) :=
      ⟨fun h => (h.and hh).mono fun _ h' ha => h'.1 (h'.2.mpr (.inr ha)),
        fun h => (h.and hh).mono fun _ h' ha => h'.1 ((h'.2.mp ha).resolve_left hi)⟩
    rw [hhit,hmiss,← prob_one (Z.next_meas _),← measure_eq_zero_iff_ae_notMem,
      ← measureReal_eq_zero_iff,mem_union,or_iff_right (show seen S _ ∉ Z.I from hi)]
    exact ⟨hf.2.1.symm,hf.1.trans (and_iff_right hi).symm⟩

/-- Any measurable past certificate forcing a terminal hit is contained
in I ∪ G up to a null set. Conversely this whole set forces the hit. -/
theorem sharp_lower (hΩ : MeasurableSet Ω) (he : Z.Encloses Ω) (ht : 0 ≤ t)
    (ha : MeasurableSet A) :
    (∀ᵐ ω ∂law Ω, cut (earlier t) ω ∈ A → struck S Z.C (raw ω)) ↔
    ∀ᵐ x ∂old Ω t, x ∈ A → seen S (raw x) ∈ Z.I ∪ Z.G := by
  rw [forecast_iff Ω t ha (P := struck S Z.C) (struck_meas S Z.meas)]
  have h := Z.prefix_certificates hΩ he ht
  exact ⟨fun H => (H.and h).mono fun _ hh ha => hh.2.1.mp (hh.1.mono fun _ hy => hy ha),
    fun H => (H.and h).mono fun x hh => by
      by_cases h' : x ∈ A
      · exact (hh.2.1.mpr (hh.1 h')).mono fun _ hy _ => hy
      · exact Eventually.of_forall fun _ h => (h' h).elim⟩

theorem sharp_upper (hΩ : MeasurableSet Ω) (he : Z.Encloses Ω) (ht : 0 ≤ t)
    (ha : MeasurableSet A) :
    (∀ᵐ ω ∂law Ω, cut (earlier t) ω ∈ A → ¬ struck S Z.C (raw ω)) ↔
    ∀ᵐ x ∂old Ω t, x ∈ A → seen S (raw x) ∈ Z.L := by
  rw [forecast_iff Ω t ha (P := fun X => ¬ struck S Z.C X) (struck_meas S Z.meas).compl]
  have h := Z.prefix_certificates hΩ he ht
  exact ⟨fun H => (H.and h).mono fun _ hh ha => hh.2.2.mp (hh.1.mono fun _ hy => hy ha),
    fun H => (H.and h).mono fun x hh => by
      by_cases h' : x ∈ A
      · exact (hh.2.2.mpr (hh.1 h')).mono fun _ hy _ => hy
      · exact Eventually.of_forall fun _ h => (h' h).elim⟩

end Zone
end RsaFormal.ForceFront.Saturation
