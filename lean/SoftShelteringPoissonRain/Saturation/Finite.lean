import SoftShelteringPoissonRain.Saturation.Budget

/-! # A finite stopping rule computed from successive empty-start prefixes -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

open Filter

/-- Inputs to a single evaluation. The three quantities below do not
refer to the true terminal probability. -/
structure Plan where
  site : Scene
  times : Cells
  spatialError : ℝ

def Plan.values (P : Plan) {S : Scene} (Z : Zone S) := Z.report P.site P.times

def Plan.accept (P : Plan) (p : Report) (ε : ℝ) := p.width P.spatialError ≤ ε

def setTime (S : Scene) {t : ℝ} (ht : 0 < t) : Scene := {S with T := t, pos := ht}

section
variable {S : Scene} {ι : Type} [Fintype ι] (G : Tiling S ι)
variable {t ε a v E : ℝ} {D : ℕ}

def tilingAt {ι : Type} (G : Tiling S ι) (ht : 0 < t) : Tiling (setTime S ht) ι :=
  ⟨G.cell,G.borel,G.sub,G.cover,G.separate,G.clique⟩

theorem retime_ball (R : Finset ι) (ht : 0 < t) (n : ℕ) :
    (tilingAt G ht).ball R n = G.ball R n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Tiling.ball,ih]; rfl

def finitePlan (R : Finset ι) (D : ℕ) (v E ε : ℝ) (ht : 0 < t) : Plan :=
  let r := rings R.card D v t (ε/10)
  let A := G.ball R r
  let b := divisions A.card (ε/5)
  ⟨(tilingAt G ht).crop A,dyadic b E⁻¹ t,spatial R.card D r v t⟩

/-- A bound of this form is proved for each actual plan. No estimates of
the unknown terminal law or of a stopping time are plan inputs. -/
def validPlan (Z : Zone S) (Ω : Set Pose) (t ε : ℝ) (P : Plan) :=
  Z.bounds Ω t P.site P.times P.spatialError ∧
  P.spatialError ≤ ε/10 ∧ 1 - Midpoint.Z P.site.window P.times ≤ ε/5

theorem finite_plan (Z : Zone S) (R : Finset ι) (hw : Z.W ⊆ G.patch R)
    (hd : ∀ i, (G.neighbors i).card ≤ D)
    (hv : 0 ≤ v) (hc : ∀ i, S.window.μ.real (G.cell i) ≤ v) (hE : Ceiling S E)
    (ht : 0 < t) (hε : 0 < ε) :
    validPlan Z S.F t ε (finitePlan G R D v E ε ht) := by
  let r := rings R.card D v t (ε/10)
  let A := G.ball R r
  let b := divisions A.card (ε/5)
  let V := setTime S ht
  let F := tilingAt G ht
  have hp := hE.1
  have hb : 0 < b := divisions_pos _ _
  have hm := (dyadic_mesh (inv_pos.mpr hp) ht hb).2.1
  refine ⟨?_,rings_ok _ _ hv ht.le (by positivity),?_⟩
  · apply Z.assemble S.borel Z.encloses_self ht.le
    intro f hf hr
    have hnow : now S S.F t f = P V f :=
      projected (S := S) (U := V) rfl Subset.rfl Z.W_sub hf.1 hr
    rw [hnow]
    exact (F.local_cut (R := R) (r := r) (A := A) (D := D)
      (retime_ball G R ht r).subset hv hc le_rfl hd hf (hr.root Subset.rfl hw) hm).2.2.1
  · have h₁ := (F.trimmed A).dyadic_defect (F.crop_ceiling A hE)
      (inv_pos.mpr hp) (mul_inv_cancel₀ hp.ne').le hb
    have h₂ := h₁.2.1.trans h₁.2.2
    rw [Fintype.card_coe] at h₂
    exact h₂.trans (time_ok A.card (by positivity : 0 < ε/5))

theorem validPlan.guarantee {Z : Zone S} {Ω : Set Pose} {P : Plan}
    (h : validPlan Z Ω t ε P) {p : Report} (hp : p.Below (P.values Z)) :
    p.containsBoth P.spatialError (Z.terminal Ω) (Z.terminal Ω - Z.θ Ω t) :=
  (Z.budget_bound h.1 hp).1

theorem validPlan.terminates {Z : Zone S} {Ω : Set Pose}
    (hΩ : MeasurableSet Ω) (he : Z.Encloses Ω) (ha : 0 < a) (hε : 0 < ε)
    {plans : ℕ → Plan} (h : ∀ k, validPlan Z Ω (horizon a k) ε (plans k)) :
    ∃ N, ∀ k ≥ N, ∀ p, Report.accurate p ((plans k).values Z) ε →
      Z.certified Ω (horizon a k) p (plans k).spatialError ε := by
  refine eventually_atTop.mp ?_
  filter_upwards [Z.small_eventually hΩ he ha hε] with k hk
  exact fun _ hp => Z.budget (h k).1 (h k).2.1 (h k).2.2 hk hp

/-- Every sufficiently late doubling passes the width test, for all
lower integrations satisfying the stated loss budget. Exact masses are
one such choice, by 'Report.exact_data'. -/
theorem finite_stop (Z : Zone S) (R : Finset ι) (hw : Z.W ⊆ G.patch R)
    (hd : ∀ i, (G.neighbors i).card ≤ D)
    (hv : 0 ≤ v) (hc : ∀ i, S.window.μ.real (G.cell i) ≤ v) (hE : Ceiling S E)
    (ha : 0 < a) (hε : 0 < ε) :
    ∃ N, ∀ k ≥ N,
      let P := finitePlan G R D v E ε (horizon_pos ha k)
      ∀ p, Report.accurate p (P.values Z) ε →
        Z.certified S.F (horizon a k) p P.spatialError ε :=
  validPlan.terminates S.borel Z.encloses_self ha hε (fun k =>
    finite_plan G Z R hw hd hv hc hE (horizon_pos ha k) hε)

end

end RsaFormal.ForceFront.Saturation
