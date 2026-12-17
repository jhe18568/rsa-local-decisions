import SoftShelteringPoissonRain.Late.Flow

/-! # Cancellation of the pending-cell hazards in expectation -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Late
open Window Midpoint

open Local
namespace Targets
variable {S : Scene} {α : Type} [Fintype α] (L : Targets S α) {u t v : ℝ} {n : ℕ}

variable {K : Finset α} {A : Set (α → ℝ)} {i : α}

def weighted (K : Finset α) (A : Set (α → ℝ)) (u : ℝ) := ∫ a, L.V K A u a ∂law S

theorem cancellation (K : Finset α) (hA : MeasurableSet A) (hu₀ : 0 ≤ u) (hu : u ≤ S.T) :
    Integrable (fun a => ∫ t in (0:ℝ)..u, L.drift K A a t) (law S) ∧
    (∫ a, (∫ t in (0:ℝ)..u, L.drift K A a t) ∂law S) =
      ∫ a, ∑ i ∈ Kᶜ, L.ticks i (L.V K A) u a ∂law S := by
  let g (i : α) (z : ℝ × Rain) := L.m i z.1 z.2 * L.V K A z.1 z.2
  let μ := (volume.restrict (Ioo 0 u)).prod (law S)
  have hp := L.V_past K hA
  have hg (i) (_ : i ∈ Kᶜ) : Integrable (g i) μ := L.charge_int i hp hu
  have hi := integrable_finsetSum Kᶜ hg
  have he (a : Rain) : (∫ t in (0:ℝ)..u, L.drift K A a t) =
      ∫ t in Ioo 0 u, ∑ i ∈ Kᶜ, g i (t,a) := by
    rw [intervalIntegral.integral_of_le hu₀,integral_Ioc_eq_integral_Ioo]
    simp only [drift,rate,Finset.sum_mul,g]
  simp_rw [he]
  refine ⟨hi.integral_prod_right,?_⟩
  rw [← integral_prod_symm _ hi,integral_finsetSum _ hg,
    integral_finsetSum (f := fun i => L.ticks i (L.V K A) u) _ (fun i _ => L.ticks_int i hp hu)]
  apply Finset.sum_congr rfl
  intro i hi'
  rw [L.compensate i hp hu,integral_prod _ (hg i hi')]

theorem balance (K : Finset α) (hA : MeasurableSet A) (hu₀ : 0 ≤ u) (hu : u ≤ S.T) :
    L.weighted K A u ≤ start K A + ∑ i ∈ K, ∫ a, L.ticks i (L.gain K A i) u a ∂law S := by
  obtain ⟨hd,he⟩ := L.cancellation K hA hu₀ hu
  have hl := integrable_finsetSum Kᶜ (f := fun i => L.ticks i (L.V K A) u)
    (fun i _ => L.ticks_int i (L.V_past K hA) hu)
  have hg (i) (_ : i ∈ K) : Integrable (L.ticks i (L.gain K A i) u) (law S) :=
    L.ticks_int i (L.gain_past K hA i) hu
  have hr := integrable_finsetSum K (f := fun i => L.ticks i (L.gain K A i) u) hg
  have h := integral_mono_ae ((L.V_int K hA hu).add hl)
    (((integrable_const (start K A)).add hd).add hr)
    ((S.distinct_arrivals.and S.raw_support).mono (fun _ h => L.pathwise K hA h.1 h.2 hu₀ hu))
  simp only [Pi.add_apply] at h
  have hd' : Integrable (fun a => start K A + ∫ t in (0:ℝ)..u, L.drift K A a t) (law S) :=
    (integrable_const _).add hd
  rw [integral_add (L.V_int K hA hu) hl,integral_add hd' hr,
    integral_add (integrable_const _) hd,he,integral_const,probReal_univ,one_smul,
    integral_finsetSum (f := fun i => L.ticks i (L.gain K A i) u) _ hg] at h
  unfold weighted
  linarith only [h]

theorem slice_int (K : Finset α) (hA : MeasurableSet A) (i : α)
    (hv : 0 ≤ v) (hu : u ≤ S.T) :
    Integrable (fun z : ℝ × Rain => γ v z.1 * L.V (K.erase i) (slice A i z.1) z.1 z.2)
      ((volume.restrict (Ioo 0 u)).prod (law S)) ∧
    IntegrableOn (fun t => γ v t * L.weighted (K.erase i) (slice A i t) t) (Ioo 0 u) := by
  let f (z : ℝ × Rain) := γ v z.1 * L.V (K.erase i) (slice A i z.1) z.1 z.2
  have hm : Measurable f :=
    ((gamma_cont v).measurable.comp measurable_fst).mul (L.V_slice_meas _ i hA)
  have hi : Integrable f ((volume.restrict (Ioo 0 u)).prod (law S)) := by
    refine (integrable_const (v * L.cap)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := law S)).ae
      (ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := u)))] with z hz
    rw [Real.norm_of_nonneg (mul_nonneg (gamma_nn hv _) (L.V_nn _ _ _ _))]
    exact mul_le_mul (gamma_le hv hz.1.le) (L.V_le _ _ (hz.2.le.trans hu) _) (L.V_nn _ _ _ _) hv
  have he (t : ℝ) : γ v t * L.weighted (K.erase i) (slice A i t) t =
      ∫ a, f (t,a) ∂law S := by rw [weighted,← integral_const_mul]
  simp_rw [he]
  exact ⟨hi,hi.integral_prod_left⟩

theorem gain_le (K : Finset α) (hA : MeasurableSet A) (i : α)
    (hv : 0 ≤ v) (hc : S.window.μ.real (L.cell i) ≤ v) (hu : u ≤ S.T) :
    (∫ a, L.ticks i (L.gain K A i) u a ∂law S) ≤
      ∫ t in Ioo 0 u, γ v t * L.weighted (K.erase i) (slice A i t) t := by
  let f (z : ℝ × Rain) := γ v z.1 * L.V (K.erase i) (slice A i z.1) z.1 z.2
  have hi := (L.slice_int K hA i hv hu).1
  have hg := L.charge_int i (L.gain_past K hA i) hu
  have he (t : ℝ) : γ v t * L.weighted (K.erase i) (slice A i t) t =
      ∫ a, f (t,a) ∂law S := by rw [weighted,← integral_const_mul]
  rw [L.compensate i (L.gain_past K hA i) hu]
  simp_rw [he]
  rw [← integral_prod _ hi,← integral_prod _ hg]
  apply integral_mono hg hi
  intro z
  dsimp only
  rw [gain,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (survival_le (L.m_nn _ _ _) ((L.m_le _ _ _).trans hc) _)
    (L.V_nn _ _ _ _)

/-- Volterra bound for every Borel set of clock vectors, including their
cross-coordinate constraints. The possible last successes are summed once. -/
theorem recursion (K : Finset α) (hA : MeasurableSet A) (hv : 0 ≤ v)
    (hc : ∀ i, S.window.μ.real (L.cell i) ≤ v) (hu₀ : 0 ≤ u) (hu : u ≤ S.T) :
    L.weighted K A u ≤ start K A +
      ∑ i ∈ K, ∫ t in Ioo 0 u, γ v t * L.weighted (K.erase i) (slice A i t) t :=
  (L.balance K hA hu₀ hu).trans (add_le_add le_rfl
    (Finset.sum_le_sum fun i _ => L.gain_le K hA i hv (hc i) hu))

end Targets
end RsaFormal.ForceFront.Late
