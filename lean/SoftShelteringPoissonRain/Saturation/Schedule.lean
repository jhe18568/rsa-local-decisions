import SoftShelteringPoissonRain.Saturation.Spatial

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

open SoftSheltering Filter
open RsaFormal.ForceFront.Late.Frame
variable {S U : Scene} {F : Late.Frame} {Ω : Set Pose} {t : ℝ}

variable {a ε s : ℝ} {j : Index}

def schedule (S : Scene) (hf : F.Fits S.K) (hΩ : MeasurableSet Ω)
    (hb : Turns Ω) (j : Index) (s ε : ℝ) (ht : 0 < t) : Plan :=
  let E := shapeE S.K
  let r := rings (F.C s) (F.C F.d-1) (F.v E) t (ε/10)
  let b := divisions (F.C (reach F s r)) (ε/5)
  ⟨site S hf hΩ hb ht j (reach F s r),dyadic b E⁻¹ t,errorAt S F t s r⟩

theorem Zone.plan (Z : Zone S) (he : Z.Encloses Ω) (hf : F.Fits S.K)
    (hΩ : MeasurableSet Ω) (hb : Turns Ω) (hw : Z.W ⊆ disk F Ω j s)
    (ht : 0 < t) (hε : 0 < ε) :
    validPlan Z Ω t ε (schedule S hf hΩ hb j s ε ht) := by
  let E := shapeE S.K
  let r := rings (F.C s) (F.C F.d-1) (F.v E) t (ε/10)
  let b := divisions (F.C (reach F s r)) (ε/5)
  have hE : 0 < E := (shape_ceiling S).1
  have hpos : 0 < b := divisions_pos _ _
  have hm := (dyadic_mesh (inv_pos.mpr hE) ht hpos).2.1
  exact ⟨Z.interval he hf hΩ hb ht hw hm r,
    rings_ok _ _ (le_min (sq_nonneg _) hE.le) ht.le (by positivity),
    (site_defect hf hΩ hb ht j (reach F s r) hpos).trans (time_ok _ (by positivity))⟩

def rootRadius (F : Late.Frame) := 5*F.R + Real.sqrt 2 * F.ℓ

theorem covers_two_layers (hf : F.Fits S.K) (hΩ : MeasurableSet Ω) (hb : Turns Ω)
    (z : Point) :
    (target S F hΩ hb z).W ⊆ disk F Ω (F.key z) (rootRadius F) := by
  intro p hp
  have hs : p ∈ nearPoses F Ω z (5*F.R) := (target S F hΩ hb z).W_sub hp
  refine ⟨hs.1,?_⟩
  have h₁ := within_tile (F := F) hf.step (z := F.center p) rfl
  have h₂ := within_tile (F := F) hf.step (z := z) rfl
  refine (euclid_tri _ (F.center p) _).trans ?_
  rw [euclid_sym _ (F.center p)]
  exact (add_le_add h₁ ((euclid_tri _ z _).trans (add_le_add hs.2 h₂))).trans_eq
    (by unfold rootRadius; ring)

/-- The same local construction applies to a bounded wall, to arbitrary
Borel deletions, and to the unbounded translation plane. -/
def pointPlan (S : Scene) (hf : F.Fits S.K) (hΩ : MeasurableSet Ω)
    (hb : Turns Ω) (z : Point) (ε : ℝ) (ht : 0 < t) : Plan :=
  schedule (observer S F hΩ hb z) hf hΩ hb (F.key z) (rootRadius F) ε ht

theorem point_plan (hf : F.Fits S.K) (hΩ : MeasurableSet Ω) (hb : Turns Ω) (z : Point)
    (ht : 0 < t) (hε : 0 < ε) :
    validPlan (target S F hΩ hb z) Ω t ε (pointPlan S hf hΩ hb z ε ht) :=
  (target S F hΩ hb z).plan (target_encloses hf hΩ hb z) hf hΩ hb
    (covers_two_layers hf hΩ hb z) ht hε

theorem point_stop (hf : F.Fits S.K) (hΩ : MeasurableSet Ω) (hb : Turns Ω) (z : Point)
    (ha : 0 < a) (hε : 0 < ε) :
    ∃ N, ∀ k ≥ N,
      let Z := target S F hΩ hb z
      let P := pointPlan S hf hΩ hb z ε (horizon_pos ha k)
      ∀ p, p.accurate (P.values Z) ε → Z.certified Ω (horizon a k) p P.spatialError ε :=
  validPlan.terminates hΩ (target_encloses hf hΩ hb z) ha hε
    (fun k => point_plan hf hΩ hb z (horizon_pos ha k) hε)

/-- Exact spatial integration gives a finite stopping guarantee with no
further hypothesis. The accept test is a function only of the computed
numbers at that round. -/
theorem stop_exact (hf : F.Fits S.K) (hΩ : MeasurableSet Ω) (hb : Turns Ω) (z : Point)
    (ha : 0 < a) (hε : 0 < ε) :
    ∃ k : ℕ, let Z := target S F hΩ hb z
             let P := pointPlan S hf hΩ hb z ε (horizon_pos ha k)
             P.accept (P.values Z) ε ∧
             (P.values Z).containsBoth P.spatialError (Z.terminal Ω)
               (Z.terminal Ω - Z.θ Ω (horizon a k)) := by
  obtain ⟨k,hk⟩ := point_stop hf hΩ hb z ha hε
  have he := hk k le_rfl _ (Report.exact_data _ hε)
  exact ⟨k,he.2,he.1⟩

theorem plane_stop (hf : F.Fits S.K) (z : Point) (ha : 0 < a) (hε : 0 < ε) :
    ∃ N, ∀ k ≥ N,
      let Z := target S F plane_meas plane_turns z
      let P := pointPlan S hf plane_meas plane_turns z ε (horizon_pos ha k)
      ∀ p, p.accurate (P.values Z) ε →
        Z.certified plane (horizon a k) p P.spatialError ε :=
  point_stop hf plane_meas plane_turns z ha hε

end RsaFormal.ForceFront.Saturation
