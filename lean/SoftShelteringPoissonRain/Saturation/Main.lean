import SoftShelteringPoissonRain.Saturation.Stationary
import SoftShelteringPoissonRain.Saturation.MeanStop
import SoftShelteringPoissonRain.Saturation.Path
import SoftShelteringPoissonRain.Saturation.Accepted
import SoftShelteringPoissonRain.Saturation.Common
import SoftShelteringPoissonRain.Saturation.Opening
import SoftShelteringPoissonRain.Saturation.Varying

/-! # Terminal brackets, first successful doubling and shrinking error budgets -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

open SoftSheltering Filter
open RsaFormal.ForceFront.Late.Frame
variable {S U : Scene} {F : Late.Frame} {Ω : Set Pose} {t : ℝ}

variable {a ε : ℝ}

/-- The exponential mesh tolerance of the earlier global comparison is
absent. On each round only the three computed lower masses and the
explicit spatial tail are tested. -/
theorem first_pass {Z : Zone S} (hΩ : MeasurableSet Ω) (he : Z.Encloses Ω)
    (ha : 0 < a) (hε : 0 < ε) {P : ℕ → Plan} {p : ℕ → Report}
    (h : ∀ k, validPlan Z Ω (horizon a k) ε (P k))
    (hp : ∀ k, (p k).accurate ((P k).values Z) ε) :
    ∃ k, (P k).accept (p k) ε ∧ (∀ i < k, ¬ (P i).accept (p i) ε) ∧
      (p k).containsBoth (P k).spatialError (Z.terminal Ω)
        (Z.terminal Ω - Z.θ Ω (horizon a k)) := by
  obtain ⟨N,hN⟩ := validPlan.terminates hΩ he ha hε h
  have hpass : ∃ k, (P k).accept (p k) ε := ⟨N,(hN _ le_rfl _ (hp N)).2⟩
  exact ⟨Nat.find hpass,Nat.find_spec hpass,fun _ => Nat.find_min hpass,
    (h _).guarantee (hp _).1⟩

/-- When all three numerical budgets tend to zero, there is no need to
assume that a decreasing requested width is met on each round. The
reported width and the upper endpoint for the increment both go to zero. -/
theorem shrinking_budgets {Z : Zone S} (hΩ : MeasurableSet Ω) (he : Z.Encloses Ω)
    (ha : 0 < a) {ε : ℕ → ℝ} (hl : Tendsto ε atTop (nhds 0))
    {P : ℕ → Plan} {p : ℕ → Report}
    (h : ∀ k, validPlan Z Ω (horizon a k) (ε k) (P k))
    (hp : ∀ k, (p k).accurate ((P k).values Z) (ε k)) :
    Tendsto (fun k => (p k).width (P k).spatialError) atTop (nhds 0) ∧
    Tendsto (fun k => 1 - (p k).i - (p k).l + (P k).spatialError) atTop (nhds 0) := by
  have hx (k) := (h k).guarantee (hp k).1
  have hu := ((Z.undecided_limit hΩ he).comp (horizon_grows ha)).add
    (hl.const_mul (7/10))
  rw [mul_zero,add_zero] at hu
  have hw : Tendsto (fun k => (p k).width (P k).spatialError) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_ ?_
    · exact fun k => sub_nonneg.mpr ((hx k).1.1.trans (hx k).1.2)
    · intro k
      have hb := (Z.budget_bound (h k).1 (hp k).1).2
      change (p k).width (P k).spatialError ≤ Z.undecided Ω (horizon a k) + 7/10 * ε k
      refine hb.trans ?_
      have he := add_le_add (add_le_add
        (add_le_add (h k).2.2 (le_refl (Z.undecided Ω (horizon a k))))
        (mul_le_mul_of_nonneg_left (h k).2.1 (show (0:ℝ) ≤ 3 by norm_num))) (hp k).2
      exact he.trans_eq (by ring)
  exact ⟨hw,Z.vanishing_upper hΩ he ha (q := p) (δ := fun k => (P k).spatialError)
    (fun k => ⟨hx k,le_rfl⟩) hw⟩

theorem point_first (hf : F.Fits S.K) (hΩ : MeasurableSet Ω) (hb : Turns Ω)
    (z : Point) (ha : 0 < a) (hε : 0 < ε) :
    let Z := target S F hΩ hb z
    let P := fun k => pointPlan S hf hΩ hb z ε (horizon_pos ha k)
    ∀ p : ℕ → Report, (∀ k, (p k).accurate ((P k).values Z) ε) →
      ∃ k, (P k).accept (p k) ε ∧ (∀ i < k, ¬ (P i).accept (p i) ε) ∧
        (p k).containsBoth (P k).spatialError (pointProbability S (law Ω) z)
          (pointProbability S (law Ω) z - pointProbability S (old Ω (horizon a k)) z) := by
  intro Z P p hp
  obtain ⟨k,hk,hm,hb'⟩ := first_pass hΩ (target_encloses hf hΩ hb z) ha hε (P := P)
    (fun k => point_plan hf hΩ hb z (horizon_pos ha k) hε) hp
  rw [target_final hf hΩ hb z,target_prefix hf hΩ hb] at hb'
  exact ⟨k,hk,hm,hb'⟩

/-- The empty finite field here is just a carrier for the material and
collision predicate. The sampling domain of the final statement is the
unbounded translation plane with one full turn. -/
def shape (K : Set Point) (hc : IsCompact K) (hi : (interior K).Nonempty) : Scene :=
  ⟨K,hc,hi,∅,MeasurableSet.empty,Bornology.isBounded_empty,1,zero_lt_one⟩

/-- End to end. A single frame works for every point, tolerance and
positive starting time. At the first successful test both intervals cover
the actual expectations on every ground patch of finite positive area. -/
theorem plane_saturation {K : Set Point} (hc : IsCompact K) (hi : (interior K).Nonempty) :
    ∃ (F : Late.Frame) (hf : F.Fits K),
    ∀ z : Point, ∀ a ε : ℝ, ∀ ha : 0 < a, 0 < ε →
    let S := shape K hc hi
    let Z := target S F plane_meas plane_turns z
    let P := fun k => pointPlan S hf plane_meas plane_turns z ε (horizon_pos ha k)
    (∀ k, validPlan Z plane (horizon a k) ε (P k)) ∧
    ∀ p : ℕ → Report, (∀ k, (p k).accurate ((P k).values Z) ε) →
      ∃ k, (P k).accept (p k) ε ∧ (∀ i < k, ¬ (P i).accept (p i) ε) ∧
      ∀ D : Set Point, 0 < volume.real D →
        (p k).containsBoth (P k).spatialError (areaMean S (law plane) D)
          (areaMean S (law plane) D - areaMean S (old plane (horizon a k)) D) := by
  obtain ⟨F,hf⟩ := Late.Frame.exists_fit hc hi
  refine ⟨F,hf,?_⟩
  intro z a ε ha hε S Z P
  have h (k) : validPlan Z plane (horizon a k) ε (P k) :=
    point_plan (S := S) hf plane_meas plane_turns z (horizon_pos ha _) hε
  refine ⟨h,fun p hp => ?_⟩
  obtain ⟨k,hk,hm,hb⟩ := first_pass plane_meas (target_encloses (S := S) hf
    plane_meas plane_turns z) ha hε h hp
  refine ⟨k,hk,hm,?_⟩
  intro D hd
  obtain ⟨h₁,h₂⟩ := plane_readouts (S := S) hf z hd (horizon_pos ha k)
  rw [← h₁,← h₂]
  exact hb

end RsaFormal.ForceFront.Saturation
