import SoftShelteringPoissonRain.Local.Future
import SoftShelteringPoissonRain.Front.Retained

/-! # Identification of both endpoint observables with the original laws -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Local
open Window

variable {S : Scene}

open Midpoint

variable {f g : Test} {h : ℝ} {l : Cells}

/-- The actual unmodified chronological RSA expectation. -/
def P (S : Scene) (f : Test) :=
  ∫ a, f (out (S.rsa a)) ∂process S.window.spacetime

/-- Integrate a position readout in the same factorial expansion as Q. -/
def value (S : Scene) (η : Measure ℝ) (f : Test) :=
  ∫ a, densityAt S.window univ a * f (out a) ∂tables (S.window.μ.prod η)

def Qf (S : Scene) (l : Cells) := value S (nodes l)
def approx (S : Scene) (l : Cells) (f : Test) := Qf S l f / Z S.window l

theorem Qf_indicator (S : Scene) (l : Cells) (B : Set State) :
    Qf S l (B.indicator 1) = Q S.window l (cfg ⁻¹' B) := by
  apply integral_congr_ae
  filter_upwards with a
  by_cases hb : out a ∈ B <;> by_cases hc : compatible S.window.C a <;>
    simp [out] at hb <;> simp [densityAt,indicator,hb,hc,out]

theorem Qf_one (S : Scene) (l : Cells) : Qf S l (fun _ => 1) = Z S.window l := by
  simp [Qf,Z,Q,value,mass]

theorem value_meas (S : Scene) (hf : Reads f) :
    Measurable (fun a => densityAt S.window univ a * f (out a)) :=
  (densityAt_meas _ MeasurableSet.univ).mul (Measurable.comp (g := fun a => f (cfg a))
    hf poses_meas)

theorem value_int (S : Scene) (η : Measure ℝ) [IsFiniteMeasure η] (hf : Regular f) :
    Integrable (fun a => densityAt S.window univ a * f (out a)) (tables (S.window.μ.prod η)) := by
  obtain ⟨C,hC⟩ := hf.2
  apply int_abs (value_meas S hf.1) (C := C)
  intro a
  have hu := densityAt_bounds S.window univ a
  rw [abs_mul,abs_of_nonneg hu.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans (hC _)

theorem value_add (S : Scene) (η : Measure ℝ) [IsFiniteMeasure η] (hf : Regular f)
    (hg : Regular g) : value S η (fun Y => f Y + g Y) = value S η f + value S η g := by
  unfold value
  simp_rw [mul_add]
  exact integral_add (value_int S η hf) (value_int S η hg)

theorem P_meas (S : Scene) (hf : Reads f) : Measurable (fun a => f (out (S.rsa a))) :=
  Measurable.comp (g := fun a => f (cfg a)) hf (poses_meas.comp S.rsa_meas)

theorem P_int (S : Scene) (hf : Regular f) :
    Integrable (fun a => f (out (S.rsa a))) (process S.window.spacetime) :=
  int_abs (P_meas S hf.1) (fun _ => hf.2.choose_spec _)

theorem P_add (S : Scene) (hf : Regular f) (hg : Regular g) :
    P S (fun Y => f Y + g Y) = P S f + P S g := integral_add (P_int S hf) (P_int S hg)

theorem value_exact_nonneg (S : Scene) (hf : Reads f) (hn : ∀ Y, 0 ≤ f Y) :
    value S S.window.time f = P S f := by
  have hm : Measurable (fun a => ENNReal.ofReal (f (out a))) :=
    (Measurable.comp (g := fun a => f (cfg a)) hf poses_meas).ennreal_ofReal
  have he := density S.window.C univ S.window.spacetime MeasurableSet.univ
    S.window.no_time_atoms hm
  rw [value, P,integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun a => mul_nonneg (densityAt_bounds S.window univ a).1 (hn _))
    (value_meas S hf).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => hn _)
      (P_meas S hf).aestronglyMeasurable]
  congr 1
  refine Eq.trans ?_ he.symm
  apply lintegral_congr
  intro a
  rw [hole_exposure]
  by_cases h : compatible S.window.C a <;>
    simp [densityAt,h,inside,ENNReal.ofReal_mul (hn _),mul_comm]

theorem burden_empty (S : Scene) (a : Rain) :
    burden S ∅ a = exposure S.window a := by
  rw [burden,free_empty,exposure]
  change (∫ p, _ ∂(SoftSheltering.poseMeasure.restrict S.F).restrict S.F) = _
  rw [Measure.restrict_restrict_of_subset (subset_refl S.F)]
  rfl

theorem future_value (S : Scene) {η : Measure ℝ} [IsFiniteMeasure η] {σ}
    (hm : MeasurePreserving σ S.window.time η) (hf : Reads f) :
    future S σ f 0 ∅ = value S η f := by
  have hp := map_tables hm.measurable
    ((MeasurePreserving.id S.window.μ).prod hm)
  rw [value,← hp.map_eq,integral_map hp.aemeasurable (value_meas S hf).aestronglyMeasurable,
    future]
  apply integral_congr_ae
  filter_upwards [S.tables_support] with a ha
  have he : eligibleAfter S ∅ 0 a ↔ compatible S.window.C a :=
    and_iff_left (by rw [free_empty]; exact ha)
  have hc : compatible S.window.C (timeChange σ a) ↔ compatible S.window.C a := Iff.rfl
  have ho : out (timeChange σ a) = out a := rfl
  simp only [term,densityAt,he,hc,ho,burden_empty,mem_univ,and_true,Finset.empty_union]
  split <;> simp

theorem future_exact (S : Scene) (hf : Reads f) (hn : ∀ Y, 0 ≤ f Y) :
    future S id f 0 ∅ = P S f :=
  (future_value S (MeasurePreserving.id _) hf).trans (value_exact_nonneg S hf hn)

theorem future_rounded (hl : Mesh h 0 S.T l) (hf : Reads f) :
    future S (rounded hl).slot f 0 ∅ = Qf S l f :=
  future_value S (stamp_preserving hl) hf

end RsaFormal.ForceFront.Local
