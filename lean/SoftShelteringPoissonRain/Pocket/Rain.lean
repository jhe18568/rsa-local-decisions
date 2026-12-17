import SoftShelteringPoissonRain.Pocket.Times

/-! # The exact spatial and temporal volume of the ordered six labels -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

open RsaFormal.ForceFront.Positive.Clocks
variable {A : Set Box} {z : Point} {t : ℝ}

theorem order_mass (ha : MeasurableSet A) (t : ℝ) :
    iidArray base 6 {x | inOrder A t x} =
      volume A * (ENNReal.ofReal t ^ 6 / 720) := by
  let P := {x : vector 6 | (fun i => (x i).2) ∈ A ∧ ∀ i, x i ∈ plane}
  let V := {w : Vec 6 | (∀ i, 0 < w i ∧ w i < t) ∧ StrictMono w}
  have hp : MeasurableSet P :=
    (ha.preimage (Measurable.of_eval fun i => (measurable_pi_apply i).snd)).inter
      (Measurable.forall fun i => plane_meas.mem.comp (measurable_pi_apply i)).setOf
  have hv : MeasurableSet V :=
    (Measurable.forall fun i => measurableSet_Ioo.mem.comp (measurable_pi_apply i)).setOf.inter
      (simplex_meas (Equiv.refl _))
  have he : {x | inOrder A t x} =
      (MeasurableEquiv.arrowProdEquivProdArrow Pose ℝ (Fin 6)) ⁻¹' (P ×ˢ V) := by
    ext x
    exact and_assoc.symm
  have ht : V =ᵐ[iidArray times 6] {x | (∀ i, x i < t) ∧ StrictMono x} := by
    filter_upwards [positive_ae 6] with x hx
    exact propext (and_congr_left fun _ => forall_congr' fun i => and_iff_right (hx i))
  rw [he,(split_row 6).measure_preimage (hp.prod hv).nullMeasurableSet,Measure.prod_prod,
    measure_congr ht,ordered_box]
  have he' : iidArray poseMeasure 6 P = volume A := spatial_poses ha
  rw [he']
  norm_num [Nat.factorial]

theorem plane_law : law plane = storm := by
  have he : plane =ᵐ[poseMeasure] univ := by
    apply ae_eq_univ.mpr
    have h : (plane : Set Pose)ᶜ = (Icc (0:ℝ) (2*π))ᶜ ×ˢ (univ : Set Point) := by
      ext; simp [plane]
    rw [h,poseMeasure,Measure.prod_prod,measure_compl measurableSet_Icc (measure_ne_top _ _),
      measure_univ,Disk.angle_mass,tsub_self,zero_mul]
  have hm : intensity plane = intensity univ := by
    rw [intensity,intensity,ambient,← Measure.prod_restrict,← Measure.prod_restrict,
      Measure.restrict_congr_set he]
  simp only [law,storm,hm]

def cylinder (z : Point) (t : ℝ) : Sky := ball z 3 ×ˢ Ioo 0 t

theorem cylinder_meas (z : Point) (t : ℝ) : MeasurableSet (cylinder z t) :=
  (ball_meas _ _).prod measurableSet_Ioo

theorem cylinder_volume (z : Point) (_ht : 0 < t) :
    base (cylinder z t) = ENNReal.ofReal (9*π*t) := by
  have h := slab_base (ball z 3) (u := 0) le_rfl t
  have he := congrArg (fun μ : Measure Atom => μ univ) h
  simp only [Measure.restrict_apply_univ] at he
  rw [cylinder,he,ambient,Measure.prod_prod,ball_mass z (by norm_num),Real.volume_Ioo,sub_zero,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

def before (A : Set Box) (z : Point) (t : ℝ) (x : RowT 6) (X : Sky) :=
  inOrder A t x ∧ X ∩ cylinder z t ⊆ range x

def sixOnly (A : Set Box) (z : Point) (t : ℝ) (X : Sky) :=
  ∃ x : RowT 6, range x ⊆ X ∧ before A z t x X

theorem before_meas (ha : MeasurableSet A) (z t) :
    Measurable (fun v : RowT 6 × Sample => before A z t v.1 (raw v.2)) := by
  have he (x : RowT 6) (X : Sky) :
      X ∩ cylinder z t ⊆ range x ↔ ∀ p ∈ X, p ∈ cylinder z t → ∃ i, x i = p :=
    ⟨fun h p hp hx => h ⟨hp,hx⟩,fun h _ hp => h _ hp.1 hp.2⟩
  simp only [before,he]
  exact ((inOrder_meas ha _).mem.comp measurable_fst).and
    (all_marks measurable_snd (P := fun (v : RowT 6 × Sample) p => p ∈ cylinder z t → ∃ i, v.1 i = p)
      (((cylinder_meas z t).mem.comp measurable_snd).imp (Measurable.exists fun i =>
        (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst.fst)
          measurable_snd).mem)))

end RsaFormal.ForceFront.Pocket
