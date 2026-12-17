import SoftShelteringPoissonRain.DiskDecision.WaitIntegral

/-! # Integrating the mark-free positional domain of the annular comparison -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {n i l : ℕ} {z : Point} {y : Fin n} {J : Finset (Fin n)}
  {w : Fin n → ℕ} {S : Set (Table (Fin n))} {x : Fin n → Pose}

def relative (z : Point) (x : Fin n → Pose) := fun j => (x j).2-z

theorem relative_preserves (z n) :
    MeasurePreserving (relative (n := n) z) (iidArray poseMeasure n) volume := by
  rw [volume_pi]
  exact measurePreserving_pi _ _ (fun _ =>
    (measurePreserving_sub_right volume z).comp measurePreserving_snd)

def beltPoses (z : Point) (i : ℕ) (J : Finset (Fin n)) (S : Set (Table (Fin n))) :=
  {x | relative z x ∈ strictPart S ∧ Layout z i J x ∧
    (ringSlots z 0 (stampOn x 0)).card ≤ capacityAt 0}

theorem layout_borel (z i) (J : Finset (Fin n)) : MeasurableSet {x | Layout z i J x} := by
  have h (r : ℝ) (j : Fin n) : Measurable (fun x : Fin n → Pose => x j ∈ ball z r) :=
    (ball_meas _ _).mem.comp (measurable_pi_apply j)
  exact (Measurable.forall (h _)).setOf.inter
    (Measurable.forall fun j => (h _ j).iff measurable_const).setOf

theorem beltPoses_meas (hs : MeasurableSet S) (z i J) :
    MeasurableSet (beltPoses z i J S) := by
  have hm : MeasurableSet (fringe z 0) := (ball_meas _ _).diff (ball_meas _ _)
  have he : Measurable (fun x : Fin n → Pose => (ringSlots z 0 (stampOn x 0)).card) := by
    simp only [ringSlots,Finset.card_filter]
    exact Finset.measurable_fun_sum _ fun j _ => Measurable.ite
      (hm.preimage (measurable_pi_apply j)) measurable_const measurable_const
  exact ((strictPart_meas hs).preimage (relative_preserves _ _).measurable).inter
    ((layout_borel _ _ _).inter (measurableSet_le he measurable_const))

theorem belt_volume (hs : MeasurableSet S) (z i J) :
    iidArray poseMeasure n (beltPoses z i J S) ≤ volume S :=
  (measure_mono (show beltPoses z i J S ⊆ relative z ⁻¹' S from fun _ hp => hp.1.1)).trans_eq
    ((relative_preserves _ _).measure_preimage hs.nullMeasurableSet)

theorem core_bound (hl : Layout z i J x) {j} (hj : j ∈ J) :
    len (relative z x j) ≤ radius i := by
  rw [relative,len_sub]
  exact ((hl.2 j).mpr hj).2.le

def inverseBound (n : ℕ) := ENNReal.ofReal timePremium * (1+ENNReal.ofReal (2/baseArea))^n

theorem inverseBound_finite (n) : inverseBound n ≠ ⊤ := by unfold inverseBound; finiteness

theorem rate_product {v : Fin n → ℝ} (hv : ∀ j ∈ J, baseArea * scale (w j) ≤ v j) :
    (∏ j ∈ J, ENNReal.ofReal (2/v j)) ≤
      (1+ENNReal.ofReal (2/baseArea))^n * 16^(∑ j ∈ J, w j) := by
  have hp := baseArea_pos
  have he (j) (hj : j ∈ J) :
      ENNReal.ofReal (2/v j) ≤ ENNReal.ofReal (2/baseArea)*16^(w j) := by
    refine (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by norm_num)
      (mul_pos hp (scale_pos _)) (hv j hj))).trans_eq ?_
    rw [scale,one_div,inv_pow,← div_eq_mul_inv,div_div_eq_mul_div,mul_div_right_comm,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]
  refine (Finset.prod_le_prod he).trans ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_pow_eq_pow_sum]
  exact mul_le_mul_left ((ENNReal.pow_le_pow_left le_add_self).trans
    (pow_le_pow_right₀ le_self_add ((Finset.card_le_univ J).trans_eq (Fintype.card_fin _)))) _

def weightedIntegral (z : Point) (i : ℕ) (y : Fin n) (J : Finset (Fin n))
    (S : Set (Table (Fin n))) :=
  beltIntegral z i y (tilt i) J (beltPoses z i J S) 1

theorem weighted_volume (hs : MeasurableSet S)
    (hw : ∀ x ∈ beltPoses z i J S, ∀ j ∈ J, baseArea * scale (w j) ≤ positionRates z i x j)
    (hl : ∀ x ∈ beltPoses z i J S, ∀ j ∈ J, baseArea * scale (2*l) ≤ positionRates z i x j)
    (y : Fin n) :
    weightedIntegral z i y J S ≤ volume S * (inverseBound n * 2^l * 16^(∑ j ∈ J, w j)) := by
  rw [mul_comm (volume S)]
  refine le_trans ?_ (mul_le_mul_right (belt_volume hs z i J) _)
  rw [← setLIntegral_const]
  apply setLIntegral_mono' (beltPoses_meas hs z i J)
  intro x hx
  refine (increment_moment i y hx.2.2 (hl x hx)).trans ?_
  exact (mul_le_mul_right (rate_product (hw x hx)) _).trans_eq (by unfold inverseBound; ac_rfl)

end RsaFormal.ForceFront.DiskDecision
