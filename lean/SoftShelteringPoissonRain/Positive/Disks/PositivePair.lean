import SoftShelteringPoissonRain.Positive.Disks.ClockGain

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Round
open Disk Real
variable {S : Scene} {z : Point} {p : Pose} {t : ℝ}

theorem effect_meas (p : Pose) : Measurable (fun z : ℝ × Atom => effect p z.2.1 z.2.2 z.1) := by
  have hb : MeasurableSet {z : Pose × Pose | z.2 ∈ ball z.1.2 1} := by
    have hc : Continuous (fun z : Pose × Pose => euclid z.2.2 z.1.2) := by
      let f := Complex.equivRealProdCLM.toHomeomorph.symm
      exact (f.continuous.comp continuous_snd.snd).dist (f.continuous.comp continuous_fst.snd)
    exact (plane_meas.preimage measurable_snd).inter (measurableSet_lt hc.measurable measurable_const)
  have hu : Measurable (U p) := measurable_const.add
    (measurable_measure_prodMk_left (ν := poseMeasure)
      (hb.diff ((win_compact p.2 2).measurableSet.preimage measurable_snd))).ennreal_toReal
  have hl : Measurable (lens p) :=
    (measurable_measure_prodMk_left (ν := poseMeasure)
      (((ball_meas p.2 1).preimage measurable_snd).inter hb)).ennreal_toReal
  have hh {b : Pose → ℝ} (hm : Measurable b) :
      Measurable (fun z : ℝ × Atom => spread (U p z.2.1) (b z.2.1) z.2.2 z.1) := by
    refine Measurable.ite (measurableSet_lt measurable_snd.snd measurable_fst) ?_ measurable_const
    exact ((((hu.comp measurable_snd.fst).mul measurable_snd.snd).neg.exp).ennreal_ofReal.mul
      (((hm.comp measurable_snd.fst).mul (measurable_fst.sub measurable_snd.snd)).neg.exp).ennreal_ofReal)
  exact (hh (b := fun q => π - lens p q) (measurable_const.sub hl)).sub
    (hh (b := fun _ => π) measurable_const)

def secondEffect (p : Pose) (t : ℝ) :=
  ∫⁻ q in annulus p, ∫⁻ s, effect p q s t ∂times ∂poseMeasure

theorem guard_mass (h : S.K = K) (hp : p ∈ ball z (1/2)) (ht : 0 < t) :
    (guard S z p t).mass S 1 = noArrival π t + secondEffect p t := by
  let Q := guard S z p t
  rw [Task.budget (guard_valid S z p t) (guard_borel S z p t),Finset.sum_range_one,one_step,
    empty_guard h hp ht]
  apply congrArg (_ + ·)
  have he : base.restrict (space (annulus p)) = (poseMeasure.restrict (annulus p)).prod times := by
    rw [split_base,show space (annulus p) = annulus p ×ˢ univ by ext; simp [space],
      ← Measure.prod_restrict,Measure.restrict_univ]
  have hm : Measurable (fun x : Atom => effect p x.1 x.2 t) :=
    (effect_meas p).comp (f := Prod.mk t) measurable_prodMk_left
  rw [secondEffect,← lintegral_prod _ hm.aemeasurable,← he,← lintegral_indicator
    (s := space (annulus p)) ((annulus_meas _).preimage measurable_fst)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := ambient) (MeasurableSet.univ.prod
    (measurableSet_Ioi (a := (0:ℝ))) : MeasurableSet ((univ : Set Pose) ×ˢ Ioi (0:ℝ)))] with x hx
  rw [(guard_region h hp t).2.1]
  by_cases hq : x.1 ∈ annulus p
  · rw [ite_eq_left hq,indicator_of_mem (show x ∈ space (annulus p) from hq)]
    rw [← empty_guard h hp ht]
    exact second_charge h hp x.1 ht hx.2
  · rw [ite_eq_right hq,indicator_of_notMem (show x ∉ space (annulus p) from hq)]

def radialHit (p : Pose) :=
  ∫⁻ q in annulus p, ENNReal.ofReal (1 / U p q * (1 / (π - lens p q) - 1 / π)) ∂poseMeasure

theorem effect_total (h : S.K = K) (p) :
    (∫⁻ t, secondEffect p t ∂times) = radialHit p := by
  have hm := effect_meas p
  let A := poseMeasure.restrict (annulus p)
  have he (t) : secondEffect p t = ∫⁻ x, effect p x.1 x.2 t ∂A.prod times :=
    (lintegral_prod _ ((hm.comp (f := Prod.mk t) measurable_prodMk_left).aemeasurable)).symm
  simp_rw [he]
  rw [lintegral_lintegral_swap hm.aemeasurable,lintegral_prod _ hm.lintegral_prod_left'.aemeasurable]
  exact setLIntegral_congr_fun (annulus_meas _) fun _ hq => effect_integral h hq

def secondHit (S : Scene) (z : Point) :=
  ∫⁻ p in ball z (1/2), ∫⁻ t, (guard S z p t).mass S 1 ∂times ∂poseMeasure

theorem positive_cartesian (h : S.K = K) (z : Point) :
    secondHit S z = ENNReal.ofReal (1/4) +
      ∫⁻ p in ball z (1/2), radialHit p ∂poseMeasure := by
  have he (p) (hp : p ∈ ball z (1/2)) :
      (∫⁻ t, (guard S z p t).mass S 1 ∂times) = ENNReal.ofReal (1/π) + radialHit p := by
    rw [← effect_total h,← exponential pi_pos,← lintegral_add_left (noArrival_meas _)]
    exact lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => guard_mass h hp ht)
  unfold secondHit
  rw [setLIntegral_congr_fun (ball_meas _ _) he,lintegral_add_left measurable_const,
    setLIntegral_const,ball_mass _ (by norm_num),← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp
  ring

theorem second_le (h : S.K = K) (z : Point) :
    secondHit S z ≤ storm (hitEvent S plane (ball z (1/2)) ⊤) := by
  rw [plus_eq (setup h z),times_top]
  apply lintegral_mono
  intro p
  apply lintegral_mono
  intro t
  exact Task.mass_le (guard_valid S z p t) S 1

end Round

end RsaFormal.ForceFront.Positive
