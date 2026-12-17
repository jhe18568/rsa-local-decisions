import SoftShelteringPoissonRain.Late.Age
import SoftShelteringPoissonRain.Front.Readout

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Late
open Midpoint Window

variable (S : Scene) {b t₀ h : ℝ} {l : Cells}

/-- Expected number actually accepted, with the original physical clocks. -/
def meanCount := ∫ a, ((S.rsa a).1 : ℝ) ∂process S.window.spacetime

theorem meanCount_nn : 0 ≤ meanCount S := integral_nonneg fun _ => Nat.cast_nonneg _

theorem count_int : Integrable (fun a => ((S.rsa a).1 : ℝ)) (process S.window.spacetime) := by
  obtain ⟨N,hN⟩ := S.accepted_capacity
  have hm := (measurable_of_countable (f := fun n : ℕ => (n : ℝ))).comp
    (measurable_cloud_count.comp S.rsa_meas)
  refine (integrable_const (N : ℝ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hN] with a ha
  have he : (S.rsa a).1 ≤ N := by simpa [countIn] using ha univ
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast he

theorem count_series :
    ENNReal.ofReal (meanCount S) = ∑' n, ENNReal.ofReal (1 / (n.factorial : ℝ)) *
      ENNReal.ofReal (n * ∫ v, layer S.window univ v ∂iidArray S.window.spacetime n) := by
  have hm : Measurable (fun a : Record Pose => ENNReal.ofReal (a.1 : ℝ)) :=
    (measurable_of_countable (f := fun n : ℕ => ENNReal.ofReal (n : ℝ))).comp measurable_cloud_count
  have he := density S.window.C univ S.window.spacetime MeasurableSet.univ
    S.window.no_time_atoms hm
  have hw : (∫⁻ a, ENNReal.ofReal ((S.rsa a).1 : ℝ) ∂process S.window.spacetime) =
      ∫⁻ a, ENNReal.ofReal ((a.1:ℝ) * densityAt S.window univ a) ∂tables S.window.spacetime := by
    refine he.trans ?_
    apply lintegral_congr
    intro a
    rw [hole_exposure]
    by_cases h : compatible S.window.C a <;>
      simp [densityAt,inside,h,ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hg : Measurable (fun a : Record Pose =>
      ENNReal.ofReal ((a.1:ℝ) * densityAt S.window univ a)) :=
    (((measurable_of_countable (f := fun n : ℕ => (n : ℝ))).comp measurable_cloud_count).mul
      (densityAt_meas S.window MeasurableSet.univ)).ennreal_ofReal
  rw [meanCount,ofReal_integral_eq_lintegral_ofReal (count_int S)
    (Filter.Eventually.of_forall fun _ => Nat.cast_nonneg _),hw,tables_integral _ hg]
  congr 1
  funext n
  rw [← integral_const_mul,ofReal_integral_eq_lintegral_ofReal
    ((bounded_integrable (layer_meas S.window MeasurableSet.univ) (layer_bounds S.window univ)).const_mul _)
    (Filter.Eventually.of_forall fun v => mul_nonneg (Nat.cast_nonneg _) (layer_bounds S.window univ v).1)]
  rfl

theorem age_layer (hl : Mesh h 0 S.T l) (hg : Relative t₀ b l) (hb : 0 < b) (n : ℕ) :
    (∫ v, layer S.window univ v ∂iidArray S.window.spacetime n) -
      (∫ v, layer S.window univ v ∂iidArray (S.window.μ.prod (nodes l)) n) ≤
    t₀^2 / (8*b^2) * (∫ v, boundary S.window ⟨n,v⟩ ∂iidArray S.window.spacetime n) +
      2 / (8*b^2) * (n * ∫ v, layer S.window univ v ∂iidArray S.window.spacetime n) := by
  have hm := layer_meas S.window (n := n) MeasurableSet.univ
  have hf := layer_bounds S.window (n := n) univ
  have hc := layer_convex S.window (n := n) univ
  have he (i : Fin n) (v : Row Pose n) (p : Pose) :
      (∫ t, layer S.window univ (Function.update v i (p,t)) ∂S.window.time) -
      (∫ t, layer S.window univ (Function.update v i (p,t)) ∂nodes l) ≤
      t₀^2 / (8*b^2) * (excluded S.window p * layer S.window univ (Function.update v i (p,0))) +
        2 / (8*b^2) * ∫ t, layer S.window univ (Function.update v i (p,t)) ∂S.window.time := by
    have h₁ := relative_midpoint hl hg S.pos.le hb (hc i v p)
      (hm.comp (update_meas i measurable_const measurable_prodMk_left))
      (fun _ => hf _) (layer_antitone S.window univ _ _ _)
      (mul_nonneg (excluded_bounds S.window p).1 (hf _).1)
      (supporting_line S.window univ i v p)
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div, le_div_iff₀ (by positivity), mul_comm]
    exact h₁
  rw [← mul_assoc (2 / (8*b^2))]
  exact (tensor_cost (W := S.window) hl (excluded_meas S.window) (excluded_bounds S.window)
    hm hf hc he (by positivity) (by positivity)).2

theorem age_defect (hl : Mesh h 0 S.T l) (hg : Relative t₀ b l) (hb : 0 < b) :
    1 - Z S.window l ≤
      (t₀^2 * (∫ p, excluded S.window p ∂S.window.μ) + 2 * meanCount S) / (8*b^2) := by
  have hn : 0 ≤ ∫ p, excluded S.window p ∂S.window.μ :=
    integral_nonneg fun p => (excluded_bounds S.window p).1
  have hz : 0 ≤ Z S.window l := mass_nonneg S.window _ _
  have hp := meanCount_nn S
  let α := t₀^2 / (8*b^2)
  let β := 2 / (8*b^2)
  have hα : 0 ≤ α := by unfold α; positivity
  have hβ : 0 ≤ β := by unfold β; positivity
  rw [add_div, ← div_mul_eq_mul_div, ← div_mul_eq_mul_div,sub_le_iff_le_add',← exact_total S.window]
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg hz
    (add_nonneg (mul_nonneg hα hn) (mul_nonneg hβ hp)))).mp
  rw [ENNReal.ofReal_add hz,ENNReal.ofReal_add (mul_nonneg hα hn) (mul_nonneg hβ hp),
    ENNReal.ofReal_mul hα,ENNReal.ofReal_mul hβ,← boundary_series S.window,count_series,
    Z,Q,mass_series S.window _ MeasurableSet.univ,mass_series S.window _ MeasurableSet.univ,
    ← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left,← ENNReal.tsum_add,← ENNReal.tsum_add]
  · refine ENNReal.tsum_le_tsum fun n => ?_
    have hm : 0 ≤ ∫ v, layer S.window univ v ∂iidArray (S.window.μ.prod (nodes l)) n :=
      integral_nonneg fun _ => (layer_bounds _ _ _).1
    have h₁ : 0 ≤ ∫ v, boundary S.window ⟨n,v⟩ ∂iidArray S.window.spacetime n :=
      integral_nonneg fun _ => boundary_nonneg _ _
    have h₂ : 0 ≤ (n:ℝ) * ∫ v, layer S.window univ v ∂iidArray S.window.spacetime n :=
      mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => (layer_bounds _ _ _).1)
    rw [mul_left_comm (ENNReal.ofReal α), mul_left_comm (ENNReal.ofReal β),
      ← mul_add, ← mul_add, ← ENNReal.ofReal_mul hα, ← ENNReal.ofReal_mul hβ,
      ← ENNReal.ofReal_add (mul_nonneg hα h₁) (mul_nonneg hβ h₂),
      ← ENNReal.ofReal_add hm (add_nonneg (mul_nonneg hα h₁) (mul_nonneg hβ h₂))]
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
      (sub_le_iff_le_add'.mp (age_layer S hl hg hb n))) bot_le
  · exact add_nonneg (mul_nonneg hα hn) (mul_nonneg hβ hp)

end RsaFormal.ForceFront.Late
