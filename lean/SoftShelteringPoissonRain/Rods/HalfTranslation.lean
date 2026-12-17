import SoftShelteringPoissonRain.Rods.HalfLine

/-! # The void probability of an extended half-line window by spatial restriction alone -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real


def move (s : ℝ) := Saturation.shift (s,0)

theorem move_law (s) : MeasurePreserving (move s) base base := by
  rw [split_base]
  exact (translate_preserves _).prod (MeasurePreserving.id _)

theorem move_good (s) : ∀ᵐ ω ∂storm, Good (move s '' raw ω) := by
  rw [ae_iff]
  exact (Positive.transport (P := fun X => ¬ Good X) (move_law s) good_meas.mem.not).trans
    (ae_iff.mp good)

theorem move_coord (s p) : coord (move s p) = coord p+s := rfl

variable {s t : ℝ} {X : Sky}

theorem move_table (h : Good X) (hr : Good (move s '' X)) :
    move s '' accepted X = accepted (move s '' X) :=
  rigid_table h hr (fun _ => rfl) (fun p => by simp [move,Saturation.shift,translate,lane])
    (fun _ _ => by rw [move_coord,move_coord,add_sub_add_right_eq_sub])

theorem move_silent (a b t) (h : Good X) (hr : Good (move s '' X)) :
    silent (a+s) (b+s) t (move s '' X) ↔ silent a b t X := by
  rw [silent_iff hr,silent_iff h,← move_table h hr]
  simp only [forall_mem_image,move_coord,mem_Ioo,add_lt_add_iff_right]
  rfl

theorem move_Q (a b t s) : Q (a+s) (b+s) t = Q a b t := by
  refine congrArg ENNReal.toReal ((Positive.transport (P := silent (a+s) (b+s) t)
    (move_law s) (empty_meas _ _ _).mem).symm.trans ?_)
  apply measure_congr
  filter_upwards [good,move_good s] with ω h hr
  exact propext (move_silent _ _ _ h hr)

def endTest (s t : ℝ) (X : Sky) := silent s (1+s) t (X ∩ startsAt s)

theorem starts_meas (s) : MeasurableSet (startsAt s) :=
  measurableSet_le measurable_const coord_meas

theorem end_meas (s t) : Measurable (fun ω => endTest s t (raw ω)) := by
  simpa only [raw_cut,endTest] using
    (silent_meas (a := fun _ => s) (b := fun _ => 1+s) (t := fun _ => t)
      measurable_const measurable_const measurable_const (cut_meas (starts_meas s)))

theorem end_price (s t) : storm.real {ω | endTest s t (raw ω)} = half 1 t := by
  refine congrArg ENNReal.toReal ((Positive.transport (P := endTest s t)
    (move_law s) (end_meas _ _)).symm.trans ?_)
  apply measure_congr
  filter_upwards [good,move_good s] with ω h hr
  have he : move s '' raw ω ∩ startsAt s = move s '' (raw ω ∩ leftSideᶜ) := by
    rw [← image_inter_preimage]
    congr 2
    ext p; simp [startsAt,move_coord,leftSide]
  change endTest s t (move s '' raw ω) = halfSilent false 1 t (raw ω)
  rw [endTest,he]
  simpa only [zero_add,halfSilent,Bool.false_eq_true,ite_false] using
    propext (move_silent 0 1 t (h.sub inter_subset_left) (hr.sub (image_mono
      (show raw ω ∩ leftSideᶜ ⊆ raw ω from inter_subset_left))))

def rawStrip (s t : ℝ) := strip 0 s ×ˢ Ioo 0 t

theorem half_iff (h : Good X) (hc : clean 0 X) (hd : clean s X) (hs : 0 ≤ s) (t) :
    halfSilent false (1+s) t X ↔ (∀ p ∈ X, p ∉ rawStrip s t) ∧ endTest s t X := by
  have he (A : Sky) : past t (X ∩ A) = past t X ∩ A := inter_right_comm ..
  change silent 0 (1+s) t (X ∩ leftSideᶜ) ↔ _
  rw [← starts_zero,silent,he,half_strip (X := past t X) (h.sub inter_subset_left)
    (hc.sub inter_subset_left) hs,endTest,silent,he]
  apply and_congr
  · exact ⟨fun g p hp hu => (strip_iff.mp hu.1).2.2.not_ge
      (g _ ⟨hp,hu.2.2⟩ (strip_iff.mp hu.1).1 (strip_iff.mp hu.1).2.1.le),
      fun g p hp hl hx => le_of_not_gt fun hu => g p hp.1 ⟨strip_iff.mpr
        ⟨hl,lt_of_le_of_ne hx (hc _ hp.1).2.2.1.symm,hu⟩,(h.2.2 hp.1).2,hp.2⟩⟩
  · refine forall_congr' fun p => forall_congr' fun hp => ?_
    have hx := lt_of_le_of_ne (show s ≤ coord p from hp.1.2) (hd _ hp.1.1.1).2.2.1.symm
    exact not_congr (and_congr_left' (iff_of_true (hs.trans_lt hx) hx))

theorem rawStrip_mass (hs : 0 ≤ s) (t : ℝ) :
    base (rawStrip s t) = ENNReal.ofReal (s*t) := by
  have he := congrArg (fun μ : Measure Atom => μ univ) (slab_base (strip 0 s) le_rfl t)
  simp only [Measure.restrict_apply_univ] at he
  rw [rawStrip,he,ambient,Measure.prod_prod,strip_mass,Real.volume_Ioo,sub_zero,sub_zero,
    ENNReal.ofReal_mul hs]

theorem half_extension (hs : 0 ≤ s) (ht : 0 ≤ t) :
    half (1+s) t = exp (-(s*t)) * half 1 t := by
  let D := rawStrip s t
  have hm : MeasurableSet D := (strip_meas _ _).prod measurableSet_Ioo
  have he : {ω | halfSilent false (1+s) t (raw ω)} =ᵐ[storm]
      {ω | (∀ p ∈ raw ω, p ∉ D) ∧ endTest s t (raw ω)} := by
    filter_upwards [good,clean_ae 0,clean_ae s] with ω h hc hd
    exact propext (half_iff h hc hd hs t)
  have hr : ReadsPart Dᶜ (endTest s t) := by
    have hx : startsAt s ⊆ Dᶜ := fun _ hu hp => (strip_iff.mp hp.1).2.2.not_ge hu
    intro X
    rw [endTest,endTest,inter_assoc,inter_eq_self_of_subset_right hx]
  have hl : ReadsPart D (fun X => ∀ p ∈ X, p ∉ D) :=
    fun _ => ⟨fun h p hp => h p hp.1,fun h p hp hd => h p ⟨hp,hd⟩ hd⟩
  have hm' : Measurable (fun ω => ∀ p ∈ raw ω, p ∉ D) :=
    all_marks measurable_id (P := fun (_ : Sample) p => p ∉ D) (hm.compl.mem.comp measurable_snd)
  have : IsFiniteMeasure (base.restrict D) :=
    isFiniteMeasure_restrict.mpr ((rawStrip_mass hs t).trans_ne ENNReal.ofReal_ne_top)
  rw [half,measureReal_def,measure_congr he,
    parts hm hm' (end_meas _ _) hl hr,Saturation.void_law _ hm,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (exp_pos _).le,measureReal_def,rawStrip_mass hs t,
    ENNReal.toReal_ofReal (mul_nonneg hs ht),← end_price s t]
  rfl

end RsaFormal.ForceFront.Rods
