import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import SoftShelteringPoissonRain.Late.Joint

/-! # One-cell mean and a version of the joint density below the envelope -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Late
open Window Midpoint

open Local
namespace Targets
variable {S : Scene} {α : Type}  (L : Targets S α) {u t v : ℝ} {n : ℕ}

/-- Isolate one specified side and cell without altering its rain. -/
def single (i : α) : Targets S Unit where
  cell _ := L.cell i
  side _ := L.side i
  borel _ := L.borel i
  side_meas _ := L.side_meas i
  separate := fun _ _ => Subsingleton.elim _ _
  clique _ := L.clique i


theorem mean_available (i : α) (hc : S.window.μ.real (L.cell i) ≤ v)
    (hu₀ : 0 ≤ u) (hu : u ≤ S.T) :
    (∫ a, L.m i u a ∂law S) ≤ γ v u := by
  let B := L.single i
  have hv : 0 ≤ v := measureReal_nonneg.trans hc
  have hw := B.balance ∅ MeasurableSet.univ hu₀ hu
  have hw' : B.weighted ∅ univ u ≤ 1 := by simpa [start] using hw
  have he (a) : L.m i u a ≤ γ v u * B.V ∅ univ u a := by
    by_cases hf : L.found i u a
    · rw [L.closed hf]
      exact mul_nonneg (gamma_nn hv _) (B.V_nn _ _ _ _)
    have he : B.event ∅ univ u a := ⟨fun j =>
      iff_of_false (by cases j; exact hf) (Finset.notMem_empty _),trivial⟩
    have hr : B.rate ∅ u a = L.m i u a := by simp [rate]; rfl
    rw [V,potential,ite_eq_left he,hr,← div_le_iff₀ (Real.exp_pos _),div_eq_mul_inv,← Real.exp_neg]
    exact survival_le (L.m_nn i u a) ((L.m_le _ _ _).trans hc) u
  refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall (L.m_nn i u))
    ((B.V_int ∅ MeasurableSet.univ hu).const_mul (γ v u)) (Filter.Eventually.of_forall he)) ?_
  rw [integral_const_mul]
  exact mul_le_of_le_one_right (gamma_nn hv _) hw'

variable [Fintype α]

abbrev cube (α : Type) [Fintype α] (u : ℝ) :=
  Measure.pi (fun _ : α => volume.restrict (Ioo (0:ℝ) u))

theorem clock_density (α : Type) [Fintype α] (hv : 0 ≤ v) (u : ℝ) :
    Measure.pi (fun _ : α => clock v u) = (cube α u).withDensity
      (fun x => ENNReal.ofReal (∏ i, γ v (x i))) := by
  apply Measure.pi_eq
  intro s hs
  let μ (i : α) := (volume.restrict (Ioo (0:ℝ) u)).restrict (s i)
  have hg (i : α) : Integrable (γ v) (μ i) :=
    (((gamma_cont v).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self).integrable).restrict
  have hp := Integrable.fintype_prod (μ := μ) (f := fun _ => γ v) hg
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),cube,Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal hp (Filter.Eventually.of_forall fun x =>
      Finset.prod_nonneg fun i _ => gamma_nn hv (x i)),
    integral_fintype_prod_eq_prod (fun _ => γ v),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg (gamma_nn hv))]
  apply Finset.prod_congr rfl
  intro i _
  rw [ofReal_integral_eq_lintegral_ofReal (hg i) (Filter.Eventually.of_forall (gamma_nn hv)),
    clock,withDensity_apply _ (hs i)]

theorem joint_density (hv : 0 ≤ v) (hc : ∀ i, S.window.μ.real (L.cell i) ≤ v)
    (hu₀ : 0 ≤ u) (hu : u ≤ S.T) :
    ∃ f : (α → ℝ) → ℝ, Measurable f ∧ (∀ x, f x ∈ Icc 0 (∏ i, γ v (x i))) ∧
      L.joint u = (cube α u).withDensity (fun x => ENNReal.ofReal (f x)) := by
  let ν := cube α u
  let F (x : α → ℝ) := ∏ i, γ v (x i)
  let ρ := (L.joint u).rnDeriv ν
  have : IsFiniteMeasure (L.joint u) := by unfold joint; infer_instance
  have hρ : Measurable ρ := Measure.measurable_rnDeriv _ _
  have hF : Measurable F := Finset.measurable_fun_prod _ fun i _ =>
    (gamma_cont v).measurable.comp (measurable_pi_apply i)
  have h := L.joint_bound hv hc hu₀ hu
  rw [clock_density α hv] at h
  have hac : L.joint u ≪ ν :=
    (Measure.absolutelyContinuous_of_le h).trans (withDensity_absolutelyContinuous _ _)
  have he : ν.withDensity ρ = L.joint u := Measure.withDensity_rnDeriv_eq _ _ hac
  have hae : ρ ≤ᵐ[ν] (fun x => ENNReal.ofReal (F x)) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hρ
    intro s hs _
    rw [← withDensity_apply _ hs,← withDensity_apply _ hs,he]
    exact h s
  have hF₀ (x) : 0 ≤ F x := Finset.prod_nonneg (fun _ _ => gamma_nn hv _)
  refine ⟨fun x => min (ρ x).toReal (F x),hρ.ennreal_toReal.min hF,
    fun x => ⟨le_min ENNReal.toReal_nonneg (hF₀ x),min_le_right _ _⟩,he.symm.trans ?_⟩
  apply withDensity_congr_ae
  filter_upwards [hae] with x hx
  have ht := hx.trans_lt ENNReal.ofReal_lt_top
  have hl := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
  change (ρ x).toReal ≤ (ENNReal.ofReal (F x)).toReal at hl
  rw [ENNReal.toReal_ofReal (hF₀ x)] at hl
  rw [min_eq_left hl, ENNReal.ofReal_toReal ht.ne]

end Targets
end RsaFormal.ForceFront.Late
