import SoftShelteringPoissonRain.Positive.Disks.Width

/-! # Disintegrating a normalized pose into radius and relative angle -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Round
open Disk Real
variable {r s t : ℝ} {z : Point} {p q : Pose}

def sector := Ioo (-π) π

theorem sector_meas : MeasurableSet sector := measurableSet_Ioo

theorem sector_mass : volume sector = ENNReal.ofReal (2*π) := by
  rw [sector,volume_Ioo]; congr 1; ring

theorem angle_measure {w : ℝ} (h : w ∈ Icc 0 π) :
    volume.restrict sector {a : ℝ | π - |a| ≤ w} = ENNReal.ofReal (2*w) := by
  let B := Ioo (-(π-w)) (π-w)
  have he : {a : ℝ | π - |a| ≤ w} = Bᶜ := by
    ext a
    change π - |a| ≤ w ↔ ¬(- (π-w) < a ∧ a < π-w)
    rw [← abs_lt,not_lt]
    constructor <;> intro <;> linarith
  have hs : B ⊆ sector := Ioo_subset_Ioo (by linarith [h.1]) (by linarith [h.1])
  rw [he,Measure.restrict_apply' sector_meas,inter_comm,← Set.sdiff_eq,measure_sdiff hs
    measurableSet_Ioo.nullMeasurableSet (by rw [Real.volume_Ioo]; finiteness),
    sector_mass,show volume B = _ from Real.volume_Ioo,
    ← ENNReal.ofReal_sub _ (by linarith [h.2])]
  congr 1
  ring

theorem angle_integral {w : ℝ} (h : w ∈ Icc 0 π) (c : ℝ≥0∞) :
    (∫⁻ a in sector, if π - |a| ≤ w then c else 0) = c * ENNReal.ofReal (2*w) := by
  have hm : MeasurableSet {a : ℝ | π - |a| ≤ w} :=
    measurableSet_le (measurable_const.sub continuous_id.abs.measurable) measurable_const
  have he : (fun a => if π - |a| ≤ w then c else 0) =
      {a : ℝ | π - |a| ≤ w}.indicator (fun _ => c) := by ext; simp [indicator]
  rw [he,lintegral_indicator hm,setLIntegral_const,angle_measure h]

theorem polar (z : Point) (a : ℝ) {f : Pose → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂poseMeasure) =
      ∫⁻ θ, ∫⁻ r in Ioi (0:ℝ), ∫⁻ b in sector,
        ENNReal.ofReal r * f (θ,orbit z r (a+b)) ∂volume ∂volume ∂orientMeasure := by
  let g := RigidMotion2D.mk a z
  rw [poseMeasure,lintegral_prod _ hf.aemeasurable]
  apply lintegral_congr
  intro θ
  have h := hf.comp (f := Prod.mk θ) measurable_prodMk_left
  have hm := h.comp g.measurePreserving.measurable
  change (∫⁻ x, f (θ,x) ∂(volume : Measure Point)) = _
  rw [← g.measurePreserving.lintegral_comp (f := fun x => f (θ,x)) h,
    ← lintegral_comp_polarCoord_symm,polarCoord_target,show (volume : Measure Point) = volume.prod volume from rfl,
    ← Measure.prod_restrict,lintegral_prod]
  · apply lintegral_congr
    intro r
    apply lintegral_congr
    intro b
    have he : g.apply (polarCoord.symm (r,b)) = orbit z r (a+b) := by
      rw [← orbit_move z a r b]
      have he : polarCoord.symm (r,b) = orbit 0 r b := by simp [orbit]
      rw [he]
    simp only [he,smul_eq_mul]
  · exact (measurable_fst.ennreal_ofReal.mul
      (hm.comp continuous_polarCoord_symm.measurable)).aemeasurable

theorem polar_on {A : Set Pose} {a b : ℝ} (ha : 0 ≤ a) (hm : MeasurableSet A)
    (he : ∀ p, p ∈ A ↔ p ∈ plane ∧ euclid p.2 z ∈ Icc a b)
    (t : ℝ) {f : Pose → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p in A, f p ∂poseMeasure) =
      ∫⁻ θ, ∫⁻ r in Ioo a b, ∫⁻ u in sector,
        ENNReal.ofReal r * f (θ,orbit z r (t+u)) ∂volume ∂volume ∂orientMeasure := by
  have ht : ∀ᵐ θ ∂orientMeasure, θ ∈ Icc 0 (2*π) := by
    apply Measure.ae_smul_measure
    exact ae_restrict_mem measurableSet_Icc
  rw [← lintegral_indicator hm,polar z t (hf.indicator hm)]
  apply lintegral_congr_ae
  filter_upwards [ht] with θ hθ
  let F := fun r => ∫⁻ u in sector, ENNReal.ofReal r * f (θ,orbit z r (t+u))
  have hi : (volume.restrict (Ioi (0:ℝ))).restrict (Icc a b) = volume.restrict (Ioo a b) := by
    rw [Measure.restrict_congr_set (μ := volume.restrict (Ioi (0:ℝ))) Ioo_ae_eq_Icc.symm,
      Measure.restrict_restrict_of_subset (show Ioo a b ⊆ Ioi 0 from fun _ h => ha.trans_lt h.1)]
  change _ = ∫⁻ r in Ioo a b, F r
  rw [← hi,← lintegral_indicator measurableSet_Icc]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have he' (u) : (θ,orbit z r (t+u)) ∈ A ↔ r ∈ Icc a b := by
    rw [he,orbit_dist z (show 0 < r from hr).le]
    exact and_iff_right ⟨hθ,trivial⟩
  by_cases hx : r ∈ Icc a b
  · simp only [indicator,he',hx,ite_true,F]
  · simp [indicator,he',hx]

end Round

end RsaFormal.ForceFront.Positive
