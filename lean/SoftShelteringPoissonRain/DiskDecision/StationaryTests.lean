import SoftShelteringPoissonRain.DiskDecision.MovingTest

/-! # Translation invariance of the two tests under infinite planar rain -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


theorem plane_shift (z : Point) :
    MeasurePreserving (Saturation.shift z) (intensity plane) (intensity plane) := by
  have hm : MeasurePreserving (Saturation.shift z) ambient ambient :=
    (translate_preserves z).prod (MeasurePreserving.id volume)
  exact hm.restrict_preimage (plane_meas.prod measurableSet_Ioi)

theorem moved_positions (u z : Point) (X) :
    positions (arena (u+z)) (Saturation.shift z '' X) = translate z '' positions (arena u) X := by
  have h (p q : Atom) : pred (arena u) (Saturation.shift z p) (Saturation.shift z q) ↔
      pred (arena u) p q := and_congr Iff.rfl (shift_hit (S := arena u) rfl z _ _)
  rw [same_winners _ u,positions,positions,mapped_winners h,image_image,image_image]; rfl

theorem moved_legal (u z : Point) (X) :
    Saturation.shift z ⁻¹' legalFuture (arena (u+z))
        (positions (arena (u+z)) (Saturation.shift z '' X)) =
      legalFuture (arena u) (positions (arena u) X) := by
  ext q
  rw [mem_preimage,moved_positions]
  exact ⟨fun he p hp h => he _ ⟨p,hp,rfl⟩ ((shift_hit rfl z _ _).mpr h),
    by rintro he _ ⟨p,hp,rfl⟩ h; exact he p hp ((shift_hit rfl z _ _).mp h)⟩

theorem moved_target (u z : Point) (p : Pose) :
    translate z p ∈ (query (u+z)).C ↔ p ∈ (query u).C := by
  rw [target_set,target_set]
  have he : euclid (p.2+z) (u+z) = euclid p.2 u := by
    simpa using (dist_shift (p.2+z) (u+z) z).symm
  exact and_congr Iff.rfl (by change euclid (p.2+z) (u+z) < _ ↔ _; rw [he])

theorem moved_hit (u z : Point) (X) :
    struck (arena (u+z)) (query (u+z)).C (Saturation.shift z '' X) ↔
      struck (arena u) (query u).C X := by
  have h (p q : Atom) : pred (arena u) (Saturation.shift z p) (Saturation.shift z q) ↔
      pred (arena u) p q := and_congr Iff.rfl (shift_hit (S := arena u) rfl z _ _)
  rw [struck,struck,winners_eq (S := arena (u+z)) (U := arena u) rfl,mapped_winners h]
  exact ⟨by rintro ⟨_,⟨p,hp,rfl⟩,hc⟩; exact ⟨p,hp,(moved_target _ _ _).mp hc⟩,
    fun ⟨p,hp,hc⟩ => ⟨_,⟨p,hp,rfl⟩,(moved_target _ _ _).mpr hc⟩⟩

theorem moved_rate (u z : Point) (s : ℝ) (X : Sky) :
    nextRate (u+z) s (Saturation.shift z '' X) = nextRate u s X := by
  let g := Saturation.shift z
  let L := legalFuture (arena (u+z)) (positions (arena (u+z)) (g '' X))
  let P := fun Y => struck (arena (u+z)) (query (u+z)).C (Y ∩ L)
  have hm : Measurable (fun ω => P (raw ω)) :=
    ((query (u+z)).next_meas (positions (arena (u+z)) (g '' X))).mem
  have hp : MeasurePreserving g ((intensity plane).restrict (Saturation.earlier s)ᶜ)
      ((intensity plane).restrict (Saturation.earlier s)ᶜ) :=
    (plane_shift z).restrict_preimage (earlier_meas s).compl
  have he : {ω | P (g '' raw ω)} = (query u).next (positions (arena u) X) := by
    ext ω
    change struck (arena (u+z)) _ (g '' raw ω ∩ L) ↔ _
    rw [← image_inter_preimage]
    unfold g L
    rw [moved_legal,moved_hit]
    rfl
  exact congrArg ENNReal.toReal ((transport hp hm).symm.trans (congrArg _ he))

theorem test_rate (u d) {s : ℝ} (ht : 0 ≤ s) :
    law plane (tail u d s) = old plane s {ω | checkAt d s u (raw ω)} := by
  have h : MeasurePreserving (cut (Saturation.earlier s)) (law plane) (old plane s) :=
    cut_law_raw _ (earlier_meas _)
  have he : {x | test u d (raw x)} =ᵐ[old plane s] {x | checkAt d s u (raw x)} := by
    filter_upwards [old_regular (arena u) plane_meas s,old_support plane s] with x hr hp
    exact propext (checkAt_eq d u ht hp hr).symm
  rw [← measure_congr he,← h.measure_preimage (test_meas _ _).nullMeasurableSet]
  simp only [preimage_ofPred_eq,raw_cut,tail,past]

theorem stationary_test (u z : Point) (d) {s : ℝ} (ht : 0 ≤ s) :
    law plane (tail (u+z) d s) = law plane (tail u d s) := by
  have hp : MeasurePreserving (Saturation.shift z) ((intensity plane).restrict (Saturation.earlier s))
      ((intensity plane).restrict (Saturation.earlier s)) :=
    (plane_shift z).restrict_preimage (earlier_meas s)
  have hm : Measurable (fun x => checkAt d s (u+z) (raw x)) :=
    ((checkAt_joint d s).preimage (measurable_prodMk_left (x := u+z))).mem
  rw [test_rate _ _ ht,test_rate _ _ ht,← transport hp hm]
  simp only [checkAt,moved_rate]

end RsaFormal.ForceFront.DiskDecision
