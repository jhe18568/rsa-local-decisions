import SoftShelteringPoissonRain.Rods.FlankDensity

/-! # Distribution of slack and ground position inside the actual live gap -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real


def toGap (p : ℝ × ℝ) := (slack p,p.1-1)
def fromGap (s x : ℝ) := (1+x,s+(1-x))

theorem toGap_meas : Measurable toGap := slack_meas.prodMk (measurable_fst.sub measurable_const)

theorem gap_coordinates (u x : ℝ) : toGap (fromGap u x) = (u,x) := by
  ext <;> simp only [toGap,fromGap,slack] <;> ring

theorem fromGap_mem (u x : ℝ) :
    fromGap u x ∈ liveDomain ↔ 0 < u ∧ x ∈ Ioo 0 (1+u) := by
  simp only [fromGap,liveDomain,mem_ofPred_eq,mem_Ioo]
  constructor
  · rintro ⟨ha,hb,hc⟩
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨ha,hb,hc⟩
    exact ⟨by linarith,by linarith,by linarith⟩

theorem change_gap {f : ℝ × ℝ → ℝ≥0∞} (hm : Measurable f) :
    (∫⁻ p, f p) = ∫⁻ u : ℝ, ∫⁻ x : ℝ, f (fromGap u x) := by
  rw [Measure.volume_eq_prod,lintegral_prod _ hm.aemeasurable,
    ← lintegral_add_left_eq_self (fun l => ∫⁻ r : ℝ, f (l,r)) 1]
  refine Eq.trans ?_ (lintegral_lintegral_swap (f := fun x u => f (fromGap u x))
    (show Measurable (Function.uncurry fun x u => f (fromGap u x)) from
      hm.comp ((measurable_const.add measurable_fst).prodMk
        (measurable_snd.add (measurable_const.sub measurable_fst)))).aemeasurable)
  exact lintegral_congr fun x =>
    (lintegral_add_right_eq_self (μ := volume) (fun r => f (1+x,r)) (1-x)).symm

theorem gapDensity_ne_top (t u) : gapDensity t u ≠ ⊤ := ENNReal.ofReal_ne_top

/-- For every measurable nonnegative test, the gap slack u is weighted
by actual ground length dx over the entire uncovered interval (0,1+u).
The first coordinate is u and the second is the queried position x. -/
theorem gap_law (z : ℝ) {t : ℝ} (ht : 0 < t) {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ ω in distances z t ⁻¹' liveDomain, g (toGap (distances z t ω)) ∂storm) =
      ∫⁻ u in Ioi (0:ℝ), gapDensity t u * ∫⁻ x in Ioo 0 (1+u), g (u,x) := by
  have hm := hg.comp toGap_meas
  have hh := (gapDensity_meas t).comp slack_meas
  change (∫⁻ ω in distances z t ⁻¹' liveDomain, (g ∘ toGap) (distances z t ω) ∂storm) = _
  rw [← setLIntegral_map liveDomain_meas hm (distances_meas z t),
    ← jointLaw,distance_law z ht,← lintegral_indicator liveDomain_meas,distanceDensity,
    lintegral_withDensity_eq_lintegral_mul _ hh (hm.indicator liveDomain_meas),
    change_gap (hh.mul (hm.indicator liveDomain_meas)),← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro u
  by_cases hu : 0 < u
  · rw [indicator_of_mem (show u ∈ Ioi (0:ℝ) from hu),
      ← lintegral_indicator measurableSet_Ioo,← lintegral_const_mul' _ _ (gapDensity_ne_top t u)]
    apply lintegral_congr
    intro x
    have hs : slack (fromGap u x) = u := congrArg Prod.fst (gap_coordinates u x)
    simp only [Pi.mul_apply,Function.comp_apply,hs,indicator,fromGap_mem,hu,true_and,
      gap_coordinates]
  · rw [indicator_of_notMem (show u ∉ Ioi (0:ℝ) from hu)]
    simp only [Pi.mul_apply,indicator,fromGap_mem,hu,false_and,ite_false,mul_zero,
      lintegral_zero]

end RsaFormal.ForceFront.Rods
