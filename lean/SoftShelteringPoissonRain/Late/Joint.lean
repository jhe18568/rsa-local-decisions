import SoftShelteringPoissonRain.Late.Reference

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Late
open Window Midpoint

open Local
namespace Targets
variable {S : Scene} {α : Type} [Fintype α] (L : Targets S α) {u t v : ℝ} {n : ℕ}

variable {K : Finset α} {A : Set (α → ℝ)} {i : α}

theorem weighted_nn (K : Finset α) (A : Set (α → ℝ)) (u : ℝ) : 0 ≤ L.weighted K A u :=
  integral_nonneg (L.V_nn K A u)

theorem weighted_le (K : Finset α) (hA : MeasurableSet A) (hv : 0 ≤ v)
    (hc : ∀ i, S.window.μ.real (L.cell i) ≤ v) (hu₀ : 0 ≤ u) (hu : u ≤ S.T) :
    ENNReal.ofReal (L.weighted K A u) ≤ reference K v u A := by
  induction K using Finset.strongInductionOn generalizing u A with
  | _ K ih =>
    apply le_trans (ENNReal.ofReal_le_ofReal (L.recursion K hA hv hc hu₀ hu))
    by_cases he : K = ∅
    · subst K
      rw [reference_start,Measure.dirac_apply]
      simp [start,indicator]
      split <;> simp
    rw [start,ite_eq_right (fun h => he h.1),zero_add,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => integral_nonneg fun t =>
        mul_nonneg (gamma_nn hv t) (L.weighted_nn _ _ _))]
    refine le_trans (Finset.sum_le_sum ?_) (reference_sum K hA v u)
    intro i hi
    have hint := (L.slice_int K hA i hv hu).2
    rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall
      (fun t => mul_nonneg (gamma_nn hv t) (L.weighted_nn _ _ _)))]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [ENNReal.ofReal_mul (gamma_nn hv _)]
    exact mul_le_mul_right (ih _ (Finset.erase_ssubset hi) (slice_meas _ _ hA)
      ht.1.le (ht.2.le.trans hu)) _

/-- Every specified cell has a success on its chosen side before u. -/
def complete (u : ℝ) := {a : Rain | ∀ i, L.found i u a}

theorem complete_meas (u : ℝ) : MeasurableSet (L.complete u) :=
  (Measurable.forall fun i => (L.found_meas i).mem.comp
    (measurable_prodMk_left (x := u))).setOf

def joint (u : ℝ) := ((law S).restrict (L.complete u)).map (L.stamp u)

omit [Fintype α] in
theorem joint_apply (u : ℝ) (hA : MeasurableSet A) :
    L.joint u A = law S {a | L.stamp u a ∈ A ∧ ∀ i, L.found i u a} := by
  have hm : Measurable (L.stamp u) := L.stamp_meas.comp (measurable_prodMk_left (x := u))
  rw [joint,Measure.map_apply hm hA,Measure.restrict_apply (hm hA)]
  rfl

theorem weighted_joint (u : ℝ) (hA : MeasurableSet A) :
    ENNReal.ofReal (L.weighted Finset.univ A u) = L.joint u A := by
  have hm : Measurable (L.stamp u) := L.stamp_meas.comp (measurable_prodMk_left (x := u))
  have hs := (hm hA).inter (L.complete_meas u)
  have he : L.V Finset.univ A u = ((L.stamp u ⁻¹' A) ∩ L.complete u).indicator (fun _ => (1:ℝ)) := by
    funext a
    simp [V,potential,event,exactly,rate,indicator,complete,and_comm]
  rw [weighted,he,integral_indicator_const _ hs,smul_eq_mul,mul_one,measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _),L.joint_apply _ hA]
  rfl

theorem joint_bound (hv : 0 ≤ v) (hc : ∀ i, S.window.μ.real (L.cell i) ≤ v)
    (hu₀ : 0 ≤ u) (hu : u ≤ S.T) :
    L.joint u ≤ Measure.pi (fun _ : α => clock v u) := by
  refine Measure.le_iff.mpr fun A hA => ?_
  have he := L.weighted_le Finset.univ hA hv hc hu₀ hu
  rw [L.weighted_joint u hA] at he
  have he' : marginal (Finset.univ : Finset α) v u = fun _ => clock v u := by
    funext; simp [marginal]
  rwa [reference,he'] at he

end Targets
end RsaFormal.ForceFront.Late
