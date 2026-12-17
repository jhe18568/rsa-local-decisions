import SoftShelteringPoissonRain.Rods.FirstEntry

/-! # Unit spatial density after integrating out the two auxiliary marks -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {a b t : ℝ}

theorem bounded_integral {E : Type} [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    {f : E → ℝ} (hf : Measurable f) (hb : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    Integrable f μ := by
  apply Integrable.of_bound hf.aestronglyMeasurable 1
  exact Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]; exact (hb x).2

theorem strip_integral {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ x, f x ∈ Icc (0:ℝ) 1)
    (a b : ℝ) :
    (∫ p in strip a b, f p.2.1 ∂poseMeasure) = ∫ x in Ioo a b, f x := by
  let A := Icc 0 (2*π)
  let B := Ioo a b ×ˢ Ioo (0:ℝ) 1
  have ha : IsFiniteMeasure (orientMeasure.restrict A) :=
    isFiniteMeasure_restrict.mpr (Disk.angle_mass.trans_ne ENNReal.one_ne_top)
  have hi : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.mpr (((isCompact_Icc.isBounded.subset Ioo_subset_Icc_self).prod
      (isCompact_Icc.isBounded.subset Ioo_subset_Icc_self)).measure_lt_top.ne)
  change (∫ p in A ×ˢ B, f p.2.1 ∂orientMeasure.prod volume) = _
  rw [← Measure.prod_restrict,integral_prod (fun p : Pose => f p.2.1) (bounded_integral
    (hf.comp measurable_snd.fst) (fun _ => hb _))]
  change (∫ _ in A, ∫ y in B, f y.1 ∂volume ∂orientMeasure) = _
  rw [integral_const,measureReal_restrict_apply_univ,measureReal_def,show orientMeasure A = 1 from
    Disk.angle_mass,ENNReal.toReal_one,one_smul]
  unfold B
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,
    integral_prod (fun p : Point => f p.1) (bounded_integral (hf.comp measurable_fst) (fun _ => hb _))]
  simp

def intensityAt (a b s : ℝ) :=
  ∫ x in Ioo a b, Q (left a x) (right b x) s

theorem front_meas {E : Type} [MeasurableSpace E] {x t : E → ℝ}
    (hx : Measurable x) (ht : Measurable t) (a b) :
    Measurable (fun p => Q (left a (x p)) (right b (x p)) (t p)) :=
  Q_meas (measurable_const.min (hx.sub_const _)) (measurable_const.max (hx.add_const _)) ht

/-- No boundary condition at a distant wall is used. For intervals of
any length the first accepted left endpoint sees the enlarged empty window. -/
theorem compensation (a b : ℝ) (ht : 0 ≤ t) :
    1 - Q a b t = ∫ s in (0:ℝ)..t, intensityAt a b s := by
  let G := fun p : Atom => storm (emptyAt (left a (coord p)) (right b (coord p)) p.2)
  have hm : Measurable G := measurable_measure_prodMk_left
    (silent_meas (measurable_const.min ((coord_meas.comp measurable_fst).sub_const _))
      (measurable_const.max ((coord_meas.comp measurable_fst).add_const _))
      measurable_fst.snd measurable_snd).setOf
  have hi : IsFiniteMeasure (poseMeasure.restrict (strip a b)) :=
    isFiniteMeasure_restrict.mpr (strip_bounded a b).measure_lt_top.ne
  have hg : Integrable (fun p => (G p).toReal)
      ((poseMeasure.restrict (strip a b)).prod (volume.restrict (Ioo 0 t))) :=
    bounded_integral hm.ennreal_toReal (fun _ => ⟨ENNReal.toReal_nonneg,measureReal_le_one⟩)
  rw [Q,← probReal_univ (μ := storm),← measureReal_compl (empty_meas a b t),measureReal_def,
    first_compensation,slab_base _ le_rfl,ambient,← Measure.prod_restrict,
    ← integral_toReal hm.aemeasurable (Eventually.of_forall fun _ => measure_lt_top _ _),
    integral_prod_symm _ hg,intervalIntegral.integral_of_le ht,integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards with s
  exact strip_integral (front_meas measurable_id measurable_const _ _) (fun _ => Q_bounds _ _ _) a b

end RsaFormal.ForceFront.Rods
