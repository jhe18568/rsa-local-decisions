import SoftShelteringPoissonRain.DiskDecision.TimeMap

/-! # The product density in the inner waiting variables after removing the outer clocks -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {n : ℕ} {J : Finset (Fin n)}

def stampOn (x : Fin n → Pose) (t : Fin n → ℝ) : RowT n := fun j => (x j,t j)

def waitingPrice (v : Fin n → ℝ) (J : Finset (Fin n)) (q : RowT n) :=
  ∏ j ∈ J, ENNReal.ofReal (exp (-(v j * increment J q j)))

def cumulative (J : Finset (Fin n)) (u : ↥J → ℝ) (j : ↥J) :=
  ∑ i : ↥J, if i.val ≤ j.val then u i else 0

def productDensity (v : Fin n → ℝ) (J : Finset (Fin n)) (u : ↥J → ℝ) :=
  ∏ i : ↥J, ENNReal.ofReal (exp (-(v i.val * u i)))

theorem cumulative_meas (J : Finset (Fin n)) : Measurable (cumulative J) :=
  Measurable.of_eval fun _ => Finset.measurable_fun_sum _ fun _ _ =>
    Measurable.ite (by exact measurable_const.setOf) (measurable_pi_apply _) measurable_const

theorem productDensity_meas (v : Fin n → ℝ) (J : Finset (Fin n)) :
    Measurable (productDensity v J) :=
  Finset.measurable_fun_prod _ fun _ _ =>
    ((measurable_const.mul (measurable_pi_apply _)).neg.exp).ennreal_ofReal

theorem cumulative_eq (J : Finset (Fin n)) (u : Fin n → ℝ) :
    chooseTimes J (elapsed J u) = cumulative J (chooseTimes J u) := by
  funext j
  rw [chooseTimes,elapsed_inner j.property,Finset.sum_filter]
  exact Finset.sum_subtype J (p := fun i => i ∈ J) (fun i => Iff.rfl)
    (fun i => if i ≤ j.val then u i else 0)

theorem density_eq {u : Fin n → ℝ} (hu : u ∈ positiveTimes n)
    (J : Finset (Fin n)) (v : Fin n → ℝ) (x : Fin n → Pose) :
    waitingPrice v J (stampOn x (elapsed J u)) = productDensity v J (chooseTimes J u) := by
  have hm : stamps (stampOn x (elapsed J u)) = elapsed J u := rfl
  refine Eq.trans (Finset.prod_congr (s₁ := J) (s₂ := J)
    (g := fun i => ENNReal.ofReal (exp (-(v i*u i)))) rfl (fun j hj => ?_)) ?_
  · rw [elapsed_increment hu hj hm]
  · exact Finset.prod_subtype J (p := fun i => i ∈ J) (fun i => Iff.rfl)
      (fun i => ENNReal.ofReal (exp (-(v i*u i))))

theorem tails_eq (J : Finset (Fin n)) (u : Fin n → ℝ) :
    (∏ i ∈ Jᶜ, outerClock (elapsed J u i)) = ∏ i ∈ Jᶜ, outerClock (u i) :=
  Finset.prod_congr rfl fun i hi => by rw [elapsed_outer (Finset.mem_compl.mp hi)]

/-- Conditional on the poses x the v_j are ordinary real parameters.
The change of variables only concerns this comparison integral. The
law of the real RSA waiting times has not been declared independent. -/
theorem comparison_density (J : Finset (Fin n)) (v : Fin n → ℝ) (x : Fin n → Pose)
    {f : (↥J → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ t in orderedTimes J, f (chooseTimes J t) * waitingPrice v J (stampOn x t) *
        ∏ i ∈ Jᶜ, outerClock (t i) ∂iidArray times n) =
      ∫⁻ u, f (cumulative J u) * ∏ i : ↥J, ENNReal.ofReal (exp (-(v i.val * u i)))
        ∂Measure.pi (fun _ : ↥J => times) := by
  have hm : Measurable (fun u => f (cumulative J u) * productDensity v J u) :=
    (hf.comp (cumulative_meas J)).mul (productDensity_meas v J)
  rw [← (elapsed_preserving J).lintegral_comp_emb (elapsed_embedding J)]
  refine Eq.trans ?_ (remove_outer_times J hm)
  apply lintegral_congr_ae
  have hu : ∀ᵐ u ∂iidArray times n, u ∈ positiveTimes n := by
    rw [times_eq]; exact ae_restrict_mem (positiveTimes_meas _)
  filter_upwards [hu] with u h
  rw [cumulative_eq,density_eq h,tails_eq]
  rfl

theorem voidPrice_eq (z i) (q : RowT n) :
    voidPrice z i q = waitingPrice
      (fun j => poseMeasure.real (stage z (radius i) (coords z q) j))
      (innerList z i q) q := rfl

end RsaFormal.ForceFront.DiskDecision
