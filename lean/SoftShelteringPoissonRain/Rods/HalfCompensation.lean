import SoftShelteringPoissonRain.Rods.HalfTranslation

/-! # First-entry compensation at the free boundary of the half-line -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real


variable {t : ℝ} {p : Atom} {X : Sky}

def firstHalf (t : ℝ) (p : Atom) (X : Sky) :=
  p ∈ leftSideᶜ ∧ first 0 1 t p (X ∩ leftSideᶜ)

theorem firstHalf_meas (t) : Measurable (fun u : Atom × Sample => firstHalf t u.1 (raw u.2)) := by
  have h := (first_meas 0 1 t).comp ((measurable_id (α := Atom)).prodMap
    (cut_meas leftSide_meas.compl))
  apply (leftSide_meas.compl.mem.comp measurable_fst).and
  simpa only [Function.comp_def,Prod.map_fst,Prod.map_snd,id_eq,raw_cut] using h

theorem firstHalf_unique (h : Good X) {p q} (hp : p ∈ X) (hq : q ∈ X)
    (ha : firstHalf t p X) (hb : firstHalf t q X) : p = q :=
  first_unique (h.sub inter_subset_left) ⟨hp,ha.1⟩ ⟨hq,hb.1⟩ ha.2 hb.2

theorem firstHalf_exists (h : Good X) :
    (∃ p ∈ X, firstHalf t p X) ↔ ¬ halfSilent false 1 t X := by
  change _ ↔ ¬ silent 0 1 t (X ∩ leftSideᶜ)
  rw [← first_exists (h.sub (show X ∩ leftSideᶜ ⊆ X from inter_subset_left))]
  exact ⟨fun ⟨p,hp,h₁,h₂⟩ => ⟨p,⟨hp,h₁⟩,h₂⟩,
    fun ⟨p,⟨hp,h₁⟩,h₂⟩ => ⟨p,hp,h₁,h₂⟩⟩

theorem firstHalf_insert (hc : clean 0 X) (hp : p ∈ strip 0 1 ×ˢ Ioo 0 t) :
    firstHalf t p (insert p X) ↔ halfSilent false (1+coord p) p.2 X := by
  have hx : coord p ∈ Ioo (0:ℝ) 1 := (strip_iff.mp hp.1).2
  have hd : p ∈ leftSideᶜ := hx.1.not_gt
  have he : insert p X ∩ leftSideᶜ = insert p (X ∩ leftSideᶜ) :=
    insert_inter_of_mem hd
  rw [firstHalf,and_iff_right hd,he,first_insert,first,and_iff_right hp]
  change silent _ _ _ _ ↔ silent 0 (1+coord p) p.2 (X ∩ leftSideᶜ)
  rw [right,max_eq_right (by linarith [hx.1]),add_comm (coord p) 1]
  refine forall_congr' fun q => forall_congr' fun hq => not_congr ?_
  have hu : 0 < coord q := lt_of_le_of_ne (le_of_not_gt hq.1.1.2)
    (hc _ hq.1.1.1).2.2.1.symm
  exact and_congr_left' (iff_of_true ((min_le_left _ _).trans_lt hu) hu)

theorem firstHalf_price (t : ℝ) :
    storm {ω | halfSilent false 1 t (raw ω)}ᶜ =
      ∫⁻ p in strip 0 1 ×ˢ Ioo 0 t,
        storm {ω | halfSilent false (1+coord p) p.2 (raw ω)} ∂base := by
  have he : {ω | halfSilent false 1 t (raw ω)}ᶜ =ᵐ[storm]
      {ω | ∃ p ∈ raw ω, firstHalf t p (raw ω)} :=
    good.mono fun _ h => propext (firstHalf_exists h).symm
  rw [measure_congr he,Positive.one good_meas.mem good (firstHalf_meas t)
    (fun _ h _ hp _ hq => firstHalf_unique h hp hq),
    ← lintegral_indicator ((strip_meas _ _).prod measurableSet_Ioo)]
  apply lintegral_congr
  intro p
  by_cases h : p ∈ strip 0 1 ×ˢ Ioo 0 t
  · rw [indicator_of_mem h]
    exact measure_congr ((clean_ae 0).mono fun _ hh => propext (firstHalf_insert hh h))
  · rw [indicator_of_notMem h]
    exact measure_eq_zero_iff_ae_notMem.mpr (Eventually.of_forall fun _ he => h he.2.1)

theorem half_joint {E : Type} [MeasurableSpace E] {b t : E → ℝ}
    (hb : Measurable b) (ht : Measurable t) :
    Measurable (fun v => storm {ω | halfSilent false (b v) (t v) (raw ω)}) := by
  have hm := silent_meas (a := fun _ : E × Sample => 0) measurable_const
    (hb.comp measurable_fst) (ht.comp measurable_fst)
    ((cut_meas leftSide_meas.compl).comp measurable_snd)
  have he : MeasurableSet {a : E × Sample | halfSilent false (b a.1) (t a.1) (raw a.2)} := by
    simpa only [halfSilent,Bool.false_eq_true,ite_false,Function.comp_def,raw_cut] using hm.setOf
  exact measurable_measure_prodMk_left he

theorem half_rate (ht : 0 ≤ t) :
    (∫ p in strip 0 1, half (1+p.2.1) t ∂poseMeasure) = half 1 t * kernel t := by
  have hm : Measurable (fun x => half (1+x) t) :=
    (half_joint (measurable_const.add measurable_id) measurable_const).ennreal_toReal
  rw [strip_integral hm (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩),
    kernel,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx =>
    (half_extension hx.1.le ht).trans (mul_comm _ _)

theorem half_compensation (ht : 0 ≤ t) :
    1 - half 1 t = ∫ s in (0:ℝ)..t, half 1 s * kernel s := by
  let G := fun p : Atom => storm {ω | halfSilent false (1+coord p) p.2 (raw ω)}
  have hm : Measurable G := half_joint (measurable_const.add coord_meas) measurable_snd
  have hi : IsFiniteMeasure (poseMeasure.restrict (strip 0 1)) :=
    isFiniteMeasure_restrict.mpr (strip_bounded 0 1).measure_lt_top.ne
  have hg : Integrable (fun p => (G p).toReal)
      ((poseMeasure.restrict (strip 0 1)).prod (volume.restrict (Ioo 0 t))) :=
    bounded_integral hm.ennreal_toReal (fun _ => ⟨ENNReal.toReal_nonneg,measureReal_le_one⟩)
  have hn := measureReal_compl (μ := storm) (half_meas false 1 t).setOf
  rw [probReal_univ] at hn
  rw [half,← hn,
    measureReal_def,firstHalf_price,slab_base _ le_rfl,ambient,← Measure.prod_restrict,
    ← integral_toReal hm.aemeasurable (Eventually.of_forall fun _ => measure_lt_top _ _),
    integral_prod_symm _ hg,intervalIntegral.integral_of_le ht,integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ hx => half_rate hx.1.le

end RsaFormal.ForceFront.Rods
