import SoftShelteringPoissonRain.Fluctuation.Area.Second

/-! # Covariogram of the observation window and its exact unit normalization -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

def overlap (W : Set Point) (h : Point) := volume.real (W ∩ (fun x => x+h) ⁻¹' W)

def alpha (W : Set Point) (h : Point) := overlap W h / volume.real W

variable {W : Set Point} {g : Point → ℝ} {c : ℝ}

theorem overlap_meas (hw : MeasurableSet W) : Measurable (overlap W) := by
  have h : MeasurableSet {z : Point × Point | z.2 ∈ W ∩ (fun x => x+z.1) ⁻¹' W} :=
    (hw.preimage measurable_snd).inter (hw.preimage (measurable_snd.add measurable_fst))
  exact (measurable_measure_prodMk_left (ν := volume) h).ennreal_toReal

theorem alpha_meas (hw : MeasurableSet W) : Measurable (alpha W) :=
  (overlap_meas hw).div_const _

theorem alpha_unit (hp : 0 < volume.real W) (h) : alpha W h ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg measureReal_nonneg hp.le,div_le_one_of_le₀
    (measureReal_mono inter_subset_left (finite_ground hp)) hp.le⟩

def translateIn (W : Set Point) (x h : Point) := W.indicator (1 : Point → ℝ) (x+h)

theorem translate_int (hw : MeasurableSet W) (hf : volume W ≠ ∞) :
    Integrable (Function.uncurry (translateIn W)) ((volume.restrict W).prod volume) := by
  have : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.mpr hf
  have h : Integrable (W.indicator (1 : Point → ℝ)) :=
    (integrableOn_const (C := (1:ℝ)) hf).integrable_indicator hw
  exact (measurePreserving_prod_add (volume.restrict W) volume).integrable_comp_of_integrable
    (h.comp_snd _)

theorem overlap_eq (hw : MeasurableSet W) (h : Point) :
    (∫ x in W, translateIn W x h) = overlap W h := by
  have he : (fun x => translateIn W x h) =
      ((fun x => x+h) ⁻¹' W).indicator (1 : Point → ℝ) := by ext; simp [translateIn,indicator]
  rw [he,setIntegral_indicator (hw.preimage (f := fun x : Point => x+h) (measurable_id.add_const h))]
  simp [overlap]

theorem alpha_integrable (hw : MeasurableSet W) (hp : 0 < volume.real W) :
    Integrable (alpha W) := by
  have h := (translate_int hw (finite_ground hp)).integral_prod_right
  simp only [Function.uncurry_apply_pair,overlap_eq hw] at h
  exact h.div_const _

theorem alpha_total (hw : MeasurableSet W) (hp : 0 < volume.real W) :
    (∫ h, alpha W h) = volume.real W := by
  have h := translate_int hw (finite_ground hp)
  have he (x) : (∫ y, translateIn W x y) = volume.real W :=
    (integral_add_left_eq_self (W.indicator (1 : Point → ℝ)) x).trans (integral_indicator_one hw)
  simp only [alpha,← overlap_eq hw,integral_div]
  rw [← integral_integral_swap h]
  simp only [he,setIntegral_const,smul_eq_mul,mul_div_cancel_right₀ _ hp.ne']

theorem slice_identity (hw : MeasurableSet W) (g : Point → ℝ) (x) :
    (∫ y in W, g (y-x)) = ∫ h, g h * translateIn W x h := by
  rw [← integral_indicator hw,← integral_add_left_eq_self _ x]
  refine integral_congr_ae (Eventually.of_forall fun h => ?_)
  simp only [translateIn,indicator,Pi.one_apply,add_sub_cancel_left]
  split <;> simp

theorem overlap_formula (hw : MeasurableSet W) (hf : volume W ≠ ∞)
    (hg : Measurable g) (hb : ∀ x, |g x| ≤ c) :
    (∫ x in W, ∫ y in W, g (y-x)) = ∫ h, g h * overlap W h := by
  have hi : Integrable (Function.uncurry fun (x h : Point) => g h * translateIn W x h)
      ((volume.restrict W).prod volume) :=
    (translate_int hw hf).bdd_mul (hg.comp measurable_snd).aestronglyMeasurable
      (c := c) (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hb _)
  simp_rw [slice_identity hw]
  rw [integral_integral_swap hi]
  simp_rw [integral_const_mul,overlap_eq hw]

end RsaFormal.ForceFront.Fluctuation
