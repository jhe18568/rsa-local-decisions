import SoftShelteringPoissonRain.Pocket.Slices

/-! # The ordered clock simplex in the intensity measure -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

open Positive.Clocks

theorem ordered_box (m : ℕ) (t : ℝ) :
    (iidArray times m) {x | (∀ i, x i < t) ∧ StrictMono x} =
      ENNReal.ofReal t^m / (m.factorial : ℝ≥0∞) := by
  let D := univ.pi fun _ : Fin m => Iio t
  let A := {x : Vec m | (∀ i, x i < t) ∧ StrictMono x}
  have hm : MeasurableSet D := MeasurableSet.univ_pi fun _ => measurableSet_Iio
  have he (σ : Order m) :
      (∫⁻ x in simplex σ, D.indicator (1 : Vec m → ℝ≥0∞) x ∂iidArray times m) =
        iidArray times m A := by
    have hs : MeasurableSet (simplex σ ∩ D) := (simplex_meas σ).inter hm
    rw [lintegral_indicator_one hm,Measure.restrict_apply hm,inter_comm,
      ← (reindex σ).measure_preimage hs.nullMeasurableSet]
    congr 1
    ext x
    simp only [mem_preimage,mem_inter_iff,simplex,mem_ofPred_eq,Function.comp_assoc,
      Equiv.symm_comp_self,Function.comp_id,D,Set.mem_pi,mem_univ,mem_Iio,forall_true_left,A]
    exact ⟨fun h => ⟨fun i => by simpa using h.2 (σ i),h.1⟩,fun h => ⟨h.2,fun i => h.1 _⟩⟩
  have h := partition_times (m := m) (measurable_one.indicator hm)
  simp_rw [he] at h
  rw [lintegral_indicator_one hm,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  have ht : times (Iio t) = ENNReal.ofReal t := by
    rw [times,Measure.restrict_apply measurableSet_Iio,inter_comm,Ioi_inter_Iio,Real.volume_Ioo,sub_zero]
  have hv : iidArray times m D = ENNReal.ofReal t^m := by
    unfold D
    rw [iidArray,Measure.pi_pi]
    simp [ht]
  rw [hv,show Fintype.card (Order m) = m.factorial by
    simp [Order,Fintype.card_perm]] at h
  exact (ENNReal.eq_div_iff (by positivity) (by finiteness)).mpr h.symm

def centers (x : RowT 6) : Box := fun i => (x i).1.2

def inOrder (A : Set Box) (t : ℝ) (x : RowT 6) :=
  centers x ∈ A ∧ (∀ i, (x i).1 ∈ plane) ∧ (∀ i, 0 < (x i).2 ∧ (x i).2 < t) ∧
    StrictMono (Prod.snd ∘ x)

theorem inOrder_meas {A : Set Box} (ha : MeasurableSet A) (t : ℝ) :
    MeasurableSet {x | inOrder A t x} := by
  have hm (i : Fin 6) : Measurable (fun x : RowT 6 => x i) := measurable_pi_apply i
  have hc : Measurable centers := Measurable.of_eval fun i => (hm i).fst.snd
  have ht : Measurable (fun x : RowT 6 => Prod.snd ∘ x) := Measurable.of_eval fun i => (hm i).snd
  exact (ha.preimage hc).inter (((Measurable.forall fun i => plane_meas.mem.comp (hm i).fst).and
    ((Measurable.forall fun i => (measurableSet_Ioo.mem.comp (hm i).snd)).and
      ((simplex_meas (Equiv.refl _)).mem.comp ht))).setOf)

theorem spatial_poses {A : Set Box} (ha : MeasurableSet A) :
    iidArray poseMeasure 6 {x | (fun i => (x i).2) ∈ A ∧ ∀ i, x i ∈ plane} = volume A := by
  let D := univ.pi fun _ : Fin 6 => Icc 0 (2*π)
  have hd : MeasurableSet D := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have h := measurePreserving_arrowProdEquivProdArrow ℝ Point (Fin 6)
    (fun _ => orientMeasure) (fun _ => volume)
  have he : {x : vector 6 | (fun i => (x i).2) ∈ A ∧ ∀ i, x i ∈ plane} =
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ Point (Fin 6)) ⁻¹' (D ×ˢ A) := by
    ext x
    change (_ ∧ _) ↔ (fun i => (x i).1) ∈ D ∧ (fun i => (x i).2) ∈ A
    simp only [plane,mem_prod,mem_univ,true_and,D,Set.mem_pi,forall_true_left,and_comm]
  rw [he,h.measure_preimage (hd.prod ha).nullMeasurableSet,Measure.prod_prod]
  unfold D
  rw [Measure.pi_pi]
  simp [Disk.angle_mass,volume_pi]

end RsaFormal.ForceFront.Pocket
