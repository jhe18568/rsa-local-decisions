import SoftShelteringPoissonRain.Rods.Survival

/-! # Integrating over the queried ground location in each measured gap -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real


def gapEvent (z t : ℝ) (A : Set (ℝ × ℝ)) :=
  {ω | distances z t ω ∈ liveDomain ∧ toGap (distances z t ω) ∈ A}

def groundPart (A : Set (ℝ × ℝ)) (u : ℝ) := (Prod.mk u ⁻¹' A) ∩ Ioo 0 (1+u)

def guaranteedPart := {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < 1}

theorem guaranteedPart_meas : MeasurableSet guaranteedPart :=
  (measurableSet_lt measurable_fst measurable_snd).inter (measurableSet_lt measurable_snd
    measurable_const)

theorem sure_iff {p} : p ∈ sureDomain ↔ p ∈ liveDomain ∧ toGap p ∈ guaranteedPart := by
  simp only [sureDomain,guaranteedPart,toGap,slack,mem_ofPred_eq]
  exact and_congr_right fun _ => by constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem guaranteed_length {u : ℝ} (hu : 0 < u) :
    volume (groundPart guaranteedPart u) = ENNReal.ofReal (1-u) := by
  have he : groundPart guaranteedPart u = Ioo u 1 := by
    ext x
    refine ⟨fun h => h.1,fun h => ⟨h,hu.trans h.1,?_⟩⟩
    linarith [h.2]
  rw [he,Real.volume_Ioo]

theorem weighted_gap (z : ℝ) {t : ℝ} (ht : 0 < t)
    {A : Set (ℝ × ℝ)} (ha : MeasurableSet A) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω in gapEvent z t A, f (slack (distances z t ω)) ∂storm) =
      ∫⁻ u in Ioi (0:ℝ), gapDensity t u * (f u * volume (groundPart A u)) := by
  let g := A.indicator (fun p => f p.1)
  have hg : Measurable g := (hf.comp measurable_fst).indicator ha
  have he : gapEvent z t A = ((toGap ∘ distances z t) ⁻¹' A) ∩
      (distances z t ⁻¹' liveDomain) := by ext; exact and_comm
  rw [he,← setLIntegral_indicator (ha.preimage (toGap_meas.comp (distances_meas z t)))]
  refine Eq.trans ?_ ((gap_law z ht hg).trans ?_)
  · exact lintegral_congr fun ω => by simp [g,indicator,toGap]
  · apply lintegral_congr
    intro u
    have hm : MeasurableSet (Prod.mk u ⁻¹' A) := ha.preimage measurable_prodMk_left
    have hx : (fun x => g (u,x)) = (Prod.mk u ⁻¹' A).indicator (fun _ => f u) := rfl
    rw [hx,setLIntegral_indicator hm,setLIntegral_const]
    rfl

theorem ground_weight (z : ℝ) {t : ℝ} (ht : 0 < t)
    {A : Set (ℝ × ℝ)} (ha : MeasurableSet A) :
    storm (gapEvent z t A) =
      ∫⁻ u in Ioi (0:ℝ), gapDensity t u * volume (groundPart A u) := by
  simpa only [setLIntegral_const,one_mul] using weighted_gap z ht ha
    (measurable_const (a := (1:ℝ≥0∞)))

theorem waiting_weight (z : ℝ) {t T : ℝ} (ht : 0 < t) (hT : t ≤ T) :
    storm (waitUntil z t T) = ∫⁻ u in Ioo (0:ℝ) 1,
      ENNReal.ofReal (t^2 * F t * ((1-u) * exp (-(T*u)))) := by
  have he : distances z t ⁻¹' sureDomain = gapEvent z t guaranteedPart :=
    Set.ext fun _ => sure_iff
  rw [conditional_wait z ht hT,he,weighted_gap z ht guaranteedPart_meas (quietWeight_meas t T),
    ← Ioi_inter_Iio,inter_comm,← setLIntegral_indicator measurableSet_Iio]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu' : 0 < u := hu
  have hp := F_pos t
  rw [guaranteed_length hu']
  by_cases hh : u < 1
  · rw [indicator_of_mem (show u ∈ Iio (1:ℝ) from hh),gapDensity,quietWeight,
      ← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul (by positivity)]
    have hx : exp (-(u*t)) * exp (-(u*(T-t))) = exp (-(T*u)) := by
      rw [← exp_add]; congr 1; ring
    rw [← hx]
    congr 1
    ring
  · rw [indicator_of_notMem (show u ∉ Iio (1:ℝ) from hh),
      ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (le_of_not_gt hh)),mul_zero,mul_zero]

end RsaFormal.ForceFront.Rods
