import SoftShelteringPoissonRain.Pocket.Patch

/-! # Fubini over the moving center, aperture and nine fixed-width coordinates -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

def fixedScale := ENNReal.ofReal (1/50) ^ 9

theorem scale_pos : 0 < fixedScale := by unfold fixedScale; positivity

theorem scale_fin : fixedScale ≠ ⊤ := by unfold fixedScale; finiteness

def assemble (o : Point) (s b : ℝ) (v : Fin 4 → Point) : Box :=
  Fin.cons o (Fin.cons (s,b) v)

theorem cons_pt (m) {f : (Fin (m+1) → Point) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x) = ∫⁻ o : Point, ∫⁻ y : Fin m → Point, f (Fin.cons o y) := by
  simp only [volume_pi (ι := Fin (m+1)),volume_pi (ι := Fin m)]
  exact rows_integral volume hf

theorem pose_cons_meas (m) :
    Measurable (fun z : Point × (Fin m → Point) => (Fin.cons z.1 z.2 : Fin (m+1) → Point)) := by
  refine Measurable.of_eval fun i => ?_
  cases i using Fin.cases with
  | zero => simp only [Fin.cons_zero]; exact measurable_fst
  | succ i => simp only [Fin.cons_succ]; exact (measurable_pi_apply _).comp measurable_snd

theorem split_box {f : Box → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x) =
      ∫⁻ o : Point, ∫⁻ s : ℝ, ∫⁻ b : ℝ, ∫⁻ v : Fin 4 → Point, f (assemble o s b v) := by
  rw [cons_pt 5 hf]
  apply lintegral_congr
  intro o
  have hh : Measurable (fun v : Fin 5 → Point => f (Fin.cons o v)) :=
    (hf.comp (pose_cons_meas 5)).comp (f := Prod.mk o) measurable_prodMk_left
  have hg := hh.comp (pose_cons_meas 4)
  rw [cons_pt 4 hh]
  exact lintegral_prod _ (hg.lintegral_prod_right' (ν := (volume : Measure (Fin 4 → Point)))).aemeasurable

theorem mem_assemble (z o : Point) (cross) (s H b : ℝ) (v : Fin 4 → Point) :
    assemble o s b v ∈ chart z cross H ↔
      o ∈ region z cross s ∧ s ∈ Ioo 0 H ∧ b ∈ slit ∧ v ∈ block := by
  have he : (1 : Fin 6) = (0 : Fin 5).succ := rfl
  simp only [chart,mem_ofPred_eq,assemble,he,Fin.cons_succ,Fin.cons_zero,block,Set.mem_pi,
    mem_univ,forall_true_left]

theorem fixed_integral (z o : Point) (cross) (s H : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ b : ℝ, ∫⁻ v : Fin 4 → Point,
      (chart z cross H).indicator (fun a => f (gap a)) (assemble o s b v)) =
      if o ∈ region z cross s ∧ s ∈ Ioo 0 H then f s * fixedScale else 0 := by
  have hb : MeasurableSet block := MeasurableSet.univ_pi fun _ =>
    measurableSet_Ioo.prod measurableSet_Ioo
  have he (b : ℝ) (v) : gap (assemble o s b v) = s := rfl
  by_cases h : o ∈ region z cross s ∧ s ∈ Ioo 0 H
  · rw [ite_eq_left h]
    have hi (b : ℝ) (v) : (chart z cross H).indicator (fun a => f (gap a)) (assemble o s b v) =
        slit.indicator (fun _ => block.indicator (fun _ => f s) v) b := by
      simp only [indicator,mem_assemble,h.1,h.2,true_and,he]
      split_ifs <;> tauto
    simp_rw [hi]
    have hv (b : ℝ) :
        (∫⁻ v, slit.indicator (fun _ => block.indicator (fun _ => f s) v) b) =
          slit.indicator (fun _ => f s * volume block) b := by
      by_cases hh : b ∈ slit
      · simp only [indicator_of_mem hh,lintegral_indicator hb,setLIntegral_const]
      · simp [indicator_of_notMem hh]
    simp_rw [hv]
    rw [lintegral_indicator (show MeasurableSet slit from measurableSet_Ioo),setLIntegral_const,
      block_measure,slit_measure,fixedScale,mul_assoc,pow_succ _ 8]
  · rw [ite_eq_right h]
    have hh (b v) : assemble o s b v ∉ chart z cross H :=
      fun ht => h ⟨((mem_assemble _ _ _ _ _ _ _).mp ht).1,((mem_assemble _ _ _ _ _ _ _).mp ht).2.1⟩
    simp only [indicator_of_notMem (hh _ _),lintegral_zero]

theorem mixture_box (z : Point) (cross) {H : ℝ} (hH : H ≤ 1/48)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ a in chart z cross H, f (gap a)) =
      fixedScale * ∫⁻ s in Ioo 0 H, f s * ENNReal.ofReal (weight cross s) := by
  have hg : Measurable gap := (measurable_pi_apply 1).fst
  rw [← lintegral_indicator (chart_meas _ _ _),split_box (f := (chart z cross H).indicator (fun a => f (gap a)))
    ((hf.comp hg).indicator (chart_meas _ _ _))]
  simp_rw [fixed_integral]
  have hm : Measurable (fun x : Point × ℝ =>
      if x.1 ∈ region z cross x.2 ∧ x.2 ∈ Ioo 0 H then f x.2 * fixedScale else 0) :=
    Measurable.ite ((region_joint _ _).setOf.inter (measurableSet_Ioo.preimage measurable_snd))
      ((hf.comp measurable_snd).mul measurable_const) measurable_const
  rw [lintegral_lintegral_swap hm.aemeasurable,← lintegral_const_mul' _ _ scale_fin,
    ← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro s
  by_cases hs : s ∈ Ioo 0 H
  · have he : (fun o => if o ∈ region z cross s ∧ s ∈ Ioo 0 H then f s * fixedScale else 0) =
        (region z cross s).indicator (fun _ => f s * fixedScale) := by ext; simp [hs,indicator]
    rw [he,indicator_of_mem hs,lintegral_indicator (region_meas _ _ _),setLIntegral_const,
      region_area z cross ⟨hs.1,hs.2.trans_le hH⟩]
    ac_rfl
  · simp only [hs,and_false,ite_false,lintegral_zero,indicator_of_notMem hs]

end RsaFormal.ForceFront.Pocket
