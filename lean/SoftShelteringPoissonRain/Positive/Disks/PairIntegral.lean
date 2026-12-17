import SoftShelteringPoissonRain.Positive.Disks.HitAngle

/-! # The ordered two-person Cartesian integral over the exterior ring -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Round
open Real Disk
variable {S : Scene} {z : Point}

def duo (p q : Pose) : vector 2 := ![p,q]

theorem two_integral {μ : Measure Pose} [SigmaFinite μ] {f : vector 2 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂iidArray μ 2) = ∫⁻ p, ∫⁻ q, f (duo p q) ∂μ ∂μ := by
  rw [rows_integral μ (n := 1) hf]
  apply lintegral_congr
  intro p
  have hm : Measurable (fun q => f (duo p q)) := by
    apply hf.comp
    refine Measurable.of_eval fun i => ?_
    fin_cases i
    · exact measurable_const
    · exact measurable_id
  refine Eq.trans ?_ ((measurePreserving_funUnique μ (Fin 1)).lintegral_comp hm)
  apply lintegral_congr
  intro x
  apply congrArg f
  funext i
  fin_cases i <;> rfl

theorem failV_meas (z : Point) : MeasurableSet (failQ z).V := by
  rw [failV]
  exact (win_compact _ _).measurableSet.diff (ball_meas _ _)

theorem radialLoss_meas (S : Scene) (z) : Measurable (radialLoss S z) := by
  have hm : Measurable (L z) :=
    (measurable_const.add ((extra_meas _ _).comp (measurable_pi_apply 0))).add
      ((extra_meas _ _).comp (measurable_pi_apply 1))
  exact Measurable.ite (killers_meas S (ball_meas _ _) (failV_meas z) 2)
    (measurable_const.div (hm.mul (hm.sub measurable_const))).ennreal_ofReal measurable_const

def both (S : Scene) (z : Point) := fun p q => radialLoss S z (duo p q)

theorem both_meas (S : Scene) (z : Point) : Measurable (Function.uncurry (both S z)) := by
  refine (radialLoss_meas S z).comp (f := fun x : Pose × Pose => duo x.1 x.2) ?_
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact measurable_fst
  · exact measurable_snd

theorem ring_integral (h : S.K = K) (z : Point) :
    (failQ z).mass S 2 =
      ∫⁻ p in (failQ z).V, ∫⁻ q in (failQ z).V, both S z p q ∂poseMeasure ∂poseMeasure := by
  let A := (failQ z).V
  have he : iidArray (poseMeasure.restrict A) 2 =
      (iidArray poseMeasure 2).restrict (univ.pi fun _ => A) := (Measure.restrict_pi_pi _ _).symm
  have hm : MeasurableSet (univ.pi (fun _ : Fin 2 => A)) :=
    MeasurableSet.univ_pi fun _ => failV_meas z
  unfold both
  rw [negative_cartesian h,← two_integral (μ := poseMeasure.restrict A) (radialLoss_meas S z),he,
    ← lintegral_indicator hm]
  apply lintegral_congr
  intro a
  by_cases ha : a ∈ univ.pi fun _ => A
  · rw [indicator_of_mem ha]
  · rw [indicator_of_notMem ha,radialLoss,ite_eq_right (fun h => ha fun i _ => h.1 i)]

def totalArea (r s : ℝ) := 9*π/4 + protrude (3/2) r + protrude (3/2) s

def baseWeight (r s : ℝ) := ENNReal.ofReal (1 / (totalArea r s * (totalArea r s - π)))

theorem polar_value (h : S.K = K) {r s t a θ φ : ℝ} (hr : r ∈ window) (hs : s ∈ window)
    (ha : a ∈ sector) (hθ : θ ∈ Icc 0 (2*π)) (hφ : φ ∈ Icc 0 (2*π)) :
    both S z (θ,orbit z r t) (φ,orbit z s (t+a)) =
      if π - |a| ≤ width r s then baseWeight r s else 0 := by
  let p : Pose := (θ,orbit z r t)
  let q : Pose := (φ,orbit z s (t+a))
  have hm : ∀ i, duo p q i ∈ (failQ z).V := by
    have hr' : 0 < r := by linarith [hr.1]
    have hs' : 0 < s := by linarith [hs.1]
    rw [failV,Fin.forall_fin_two]
    have hp : p ∈ win z (3/2) \ ball z (1/2) :=
      (shell_mem _ _ _ _).mpr ⟨⟨hθ,trivial⟩,(orbit_dist z hr'.le t).symm ▸ Ioo_subset_Icc_self hr⟩
    have hq : q ∈ win z (3/2) \ ball z (1/2) :=
      (shell_mem _ _ _ _).mpr ⟨⟨hφ,trivial⟩,(orbit_dist z hs'.le (t+a)).symm ▸ Ioo_subset_Icc_self hs⟩
    exact ⟨hp,hq⟩
  have hi := angle_valid (x := duo p q) (z := z) (t := t) h hr hs (abs_lt.mpr ha) rfl rfl
  have he : duo p q ∈ killers S (ball z (1/2)) (failQ z).V 2 ↔ π - |a| ≤ width r s :=
    (and_iff_right hm).trans hi
  have hl : L z (duo p q) = totalArea r s := by
    change 9*π/4 + extra z (3/2) (θ,orbit z r t) + extra z (3/2) (φ,orbit z s (t+a)) = _
    rw [protrude_eq,protrude_eq]; rfl
  unfold both radialLoss
  change (if duo p q ∈ _ then ENNReal.ofReal (1 / (L z (duo p q) * (L z (duo p q) - π))) else 0) = _
  rw [ite_cond_congr (propext he),hl]
  rfl

end Round

end RsaFormal.ForceFront.Positive
