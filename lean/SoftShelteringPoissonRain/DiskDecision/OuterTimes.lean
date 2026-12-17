import SoftShelteringPoissonRain.DiskDecision.Belt

/-! # Normalizing the outer time coordinates in the comparison integral -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


def outerClock (t : ℝ) := ENNReal.ofReal (((1+t)^2)⁻¹)

theorem outerClock_meas : Measurable outerClock := by unfold outerClock; fun_prop

theorem clock_unit : (∫⁻ t, outerClock t ∂times) = 1 := by
  let f := fun t : ℝ => ENNReal.ofReal (t ^ (-(2:ℝ)))
  have hm : Measurable f := (measurable_id.pow_const _).ennreal_ofReal
  have hh : (∫⁻ t in Ioi (1:ℝ), f t) = 1 := by
    have hn : 0 ≤ᵐ[volume.restrict (Ioi 1)] (fun u : ℝ => u ^ (-(2:ℝ))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact Real.rpow_nonneg (zero_le_one.trans (le_of_lt hu)) _
    have he : -(2:ℝ) < -1 := by norm_num
    unfold f
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_Ioi_rpow_of_lt he zero_lt_one) hn,integral_Ioi_rpow_of_lt he zero_lt_one]
    norm_num
  have hu : (fun u : ℝ => 1+u) ⁻¹' Ioi 1 = Ioi 0 := by ext; simp
  have he := (measurePreserving_add_left volume (1:ℝ)).setLIntegral_comp_preimage
    (measurableSet_Ioi (a := 1)) hm
  rw [hu] at he
  refine Eq.trans ?_ (he.trans hh)
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  dsimp only [f,outerClock]
  rw [Real.rpow_neg (by linarith [show 0 < t from ht]),Real.rpow_two]

def outerDensity {ι : Type} [Fintype ι] (u : ι → ℝ) := ∏ i, outerClock (u i)

theorem outerDensity_meas (ι : Type) [Fintype ι] :
    Measurable (outerDensity (ι := ι)) :=
  Finset.measurable_fun_prod _ fun _ _ => outerClock_meas.comp (measurable_pi_apply _)

theorem clocks_unit (ι : Type) [Fintype ι] :
    (∫⁻ u, outerDensity u ∂Measure.pi (fun _ : ι => times)) = 1 := by
  let e := (Fintype.equivFin ι).symm
  have he := measurePreserving_piCongrLeft (fun _ : ι => times) e
  rw [← he.lintegral_comp (outerDensity_meas ι)]
  have hh (u : Fin (Fintype.card ι) → ℝ) :
      outerDensity (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e u) =
      ∏ i, outerClock (u i) := by
    symm
    apply Fintype.prod_equiv e
    intro x
    simp [MeasurableEquiv.piCongrLeft]
  simp_rw [hh]
  exact (time_product _ (fun _ => outerClock) (fun _ => outerClock_meas)).trans
    (by simp [clock_unit])

variable {n : ℕ}

def chooseTimes (J : Finset (Fin n)) (t : Fin n → ℝ) := fun i : ↥J => t i.val

/-- Every nonnegative measurable test of the inner times survives the
integration of all outer times unchanged. -/
theorem remove_outer_times (J : Finset (Fin n))
    {f : (↥J → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ t, f (chooseTimes J t) * ∏ i ∈ Jᶜ, outerClock (t i) ∂iidArray times n) =
      ∫⁻ t, f t ∂Measure.pi (fun _ : ↥J => times) := by
  let K := {i : Fin n // i ∉ J}
  have he := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => times) (· ∈ J)
  have hm : Measurable (fun x : (↥J → ℝ) × (K → ℝ) => f x.1 * outerDensity x.2) :=
    (hf.comp measurable_fst).mul ((outerDensity_meas _).comp measurable_snd)
  have h := he.lintegral_comp hm
  rw [lintegral_prod_mul hf.aemeasurable (outerDensity_meas _).aemeasurable,
    clocks_unit,mul_one] at h
  have ht : Subtype.fintype (fun i => i ∈ J) = Finset.Subtype.fintype J := Subsingleton.elim _ _
  rw [ht] at h
  refine Eq.trans ?_ h
  apply lintegral_congr
  intro t
  exact congrArg (f (chooseTimes J t) * ·)
    (Finset.prod_subtype (p := fun i => i ∉ J) Jᶜ (fun _ => Finset.mem_compl)
      (fun i => outerClock (t i)))

theorem discount_split (z i) {q : RowT n} (hv : ∀ j, (q j).1 ∈ halo z (radius i))
    (ht : ∀ j, 0 < (q j).2) (δ : ℝ) :
    exponentialWeight (tableLog z i q) (tableLog z 0 q) δ =
      ENNReal.ofReal (exp (δ*tableLog z 0 q)) *
        ∏ j ∈ (innerList z i q)ᶜ, outerClock ((q j).2) := by
  rw [exponentialWeight,add_comm,exp_add,ENNReal.ofReal_mul (exp_pos _).le,outer_product z i hv ht,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)]
  rfl

end RsaFormal.ForceFront.DiskDecision
