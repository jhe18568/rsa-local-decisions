import SoftShelteringPoissonRain.Pocket.Crossing

/-! # The conditional filling law for the actual decision and coverage clocks -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {t T : ℝ} {z : Point} {cross : Bool}

theorem openingRate_meas (z t) : Measurable (openingRate z t) :=
  (openingRate_adapted z t).mono (information_order z t).2.2 le_rfl

theorem protection_actual (z cross t) : MeasurableSet (protection z cross t) :=
  (information_order z t).2.2 _ (protection_meas z cross t)

/-- A regular strict prefix realizing the prescribed centered layout
belongs to the guarantee class without waiting for any future test. -/
theorem protected_promise (z t) :
    protection z false t ≤ᵐ[law plane] promised z t := by
  filter_upwards [regular (arena z) plane_meas] with ω hr
  intro hp
  have he : raw (cut (earlier t) ω) = past t (raw ω) := raw_cut _ _
  have h := hr.sub (he.subset.trans inter_subset_left)
  obtain ⟨a,ha,hc,hi,hw⟩ := actual_layout (x := cut (earlier t) ω) (cross := false)
    hp h (he.subset.trans inter_subset_right)
  change seen (arena z) (past t (raw ω)) ∈ (query z).G
  rw [← he]
  exact centered ha hc (seen_legal h) hi hw

theorem clock_finite (z cross) (ht : 0 < t) :
    ∀ᵐ ω ∂law plane, ω ∈ protection z cross t → clock z cross ω < ⊤ := by
  cases cross
  · filter_upwards [protected_promise z t,finite_on_promise z ht.le] with ω h h'
    exact fun hp => (h' (h hp)).lt_top
  · exact (decides z).mono fun _ h _ => h.2.1.lt_top

/-- For false use the coverage time in a centered opening. For true
use the decision time in a crossing opening. This is a conditional
expectation with respect to the entire observed rain up to t. -/
theorem conditional_clock (z : Point) (cross : Bool) (ht : 0 < t) (hT : t ≤ T) :
    ∀ᵐ ω ∂law plane, ω ∈ protection z cross t →
      probabilityGiven (rainHistory t) {x | ENNReal.ofReal T < clock z cross x} ω =
        exp (-(openingRate z t ω * (T-t))) := by
  let E := {x | ENNReal.ofReal T < clock z cross x}
  let A := protection z cross t
  let g := fun ω => exp (-(openingRate z t ω * (T-t)))
  have he : MeasurableSet E := measurableSet_lt measurable_const (clock_meas z cross)
  have h := (information_order z t).2.2
  have ha : MeasurableSet[rainHistory t] A := protection_meas z cross t
  have hf : Integrable (E.indicator (1 : Sample → ℝ)) (law plane) :=
    (integrable_const _).indicator he
  have hm : Measurable[rainHistory t] g :=
    ((openingRate_adapted z t).mul_const _).neg.exp
  have hg : Integrable g (law plane) := by
    refine Integrable.of_bound (hm.mono h le_rfl).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff,neg_nonpos]
    exact mul_nonneg measureReal_nonneg (sub_nonneg.mpr hT)
  rw [← ae_restrict_iff' (h _ ha)]
  apply EventuallyEq.symm
  refine EventuallyEq.trans ?_ (condExp_restrict_ae_eq_restrict h ha hf)
  apply ae_eq_condExp_of_forall_setIntegral_eq h (hf.mono_measure Measure.restrict_le_self)
    (fun _ _ _ => (hg.mono_measure Measure.restrict_le_self).integrableOn)
    _ hm.stronglyMeasurable.aestronglyMeasurable
  intro B hb _
  have hB := h _ hb
  rw [Measure.restrict_restrict hB,setIntegral_indicator he]
  simp only [Pi.one_apply,setIntegral_const,smul_eq_mul,mul_one,measureReal_def]
  rw [history_clock z cross ht hT hb]
  have heq (ω) : g ω = (noArrival (openingRate z t ω) (T-t)).toReal :=
    (ENNReal.toReal_ofReal (exp_pos _).le).symm
  simp_rw [heq]
  exact integral_toReal ((((openingRate_meas z t).mul_const _).neg.exp).ennreal_ofReal.aemeasurable)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)

end RsaFormal.ForceFront.Pocket
