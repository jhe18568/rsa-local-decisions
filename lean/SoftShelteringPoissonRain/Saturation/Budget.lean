import SoftShelteringPoissonRain.Saturation.Exterior

/-! # Width tests for the three certified lower masses -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

open Filter

def horizon (start : ℝ) (k : ℕ) := 2^k * start

theorem horizon_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < horizon a k := by
  unfold horizon
  positivity

theorem horizon_grows {a : ℝ} (ha : 0 < a) : Tendsto (horizon a) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const ha

namespace Report
variable {q p : Report} {ε e : ℝ}

def accurate (p q : Report) (ε : ℝ) := p.Below q ∧ p.loss q ≤ ε/5

theorem exact_data (q : Report) (hε : 0 < ε) : q.accurate q ε :=
  ⟨⟨le_rfl,le_rfl,le_rfl⟩,by simp [loss]; positivity⟩

theorem in_unit {a b x : ℝ} (hx : x ∈ Icc 0 (1:ℝ)) (h : x ∈ Icc a b) :
    x ∈ Icc (max 0 a) (min 1 b) ∧ min 1 b - max 0 a ≤ b-a :=
  ⟨⟨max_le hx.1 h.1,le_min hx.2 h.2⟩,sub_le_sub (min_le_right _ _) (le_max_right _ _)⟩

end Report

namespace Zone
variable {S U : Scene} (Z : Zone S) {Ω : Set Pose} {t e a ε : ℝ} {l : Cells}

def certified (Ω : Set Pose) (t : ℝ) (p : Report) (e ε : ℝ) :=
  p.containsBoth e (Z.terminal Ω) (Z.terminal Ω - Z.θ Ω t) ∧ p.width e ≤ ε

theorem budget_bound (h : Z.bounds Ω t U l e) {p : Report}
    (hp : p.Below (Z.report U l)) :
    p.containsBoth e (Z.terminal Ω) (Z.terminal Ω - Z.θ Ω t) ∧
    p.width e ≤ (1 - Midpoint.Z U.window l) + Z.undecided Ω t + 3*e + p.loss (Z.report U l) := by
  obtain ⟨hm,hw⟩ := Report.enlarge hp h.1
  exact ⟨hm,by rw [hw,h.2.1]; linarith only [h.2.2]⟩

/-- A sufficient proof of termination. The stopping test itself uses
only the observed lower bounds and e, never the unknown indecision law. -/
theorem budget (h : Z.bounds Ω t U l e) (hs : e ≤ ε/10)
    (ht : 1 - Midpoint.Z U.window l ≤ ε/5) (hu : Z.undecided Ω t ≤ 3*ε/10)
    {p : Report} (hp : p.accurate (Z.report U l) ε) :
    Z.certified Ω t p e ε := by
  obtain ⟨hm,hw⟩ := Z.budget_bound h hp.1
  exact ⟨hm,by linarith only [hw,hs,ht,hu,hp.2]⟩

theorem small_eventually (hΩ : MeasurableSet Ω) (he : Z.Encloses Ω)
    (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ k in atTop, Z.undecided Ω (horizon a k) ≤ 3*ε/10 :=
  ((Z.undecided_limit hΩ he).comp (horizon_grows ha)).eventually_le_const (by positivity)

theorem vanishing_upper (hΩ : MeasurableSet Ω) (he : Z.Encloses Ω) (ha : 0 < a)
    {q : ℕ → Report} {δ ε : ℕ → ℝ} (hc : ∀ k, Z.certified Ω (horizon a k) (q k) (δ k) (ε k))
    (ht : Tendsto ε atTop (nhds 0)) :
    Tendsto (fun k => 1 - (q k).i - (q k).l + δ k) atTop (nhds 0) := by
  have hlim := ((Z.live_limit hΩ he).comp (horizon_grows ha)).add ht
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim ?_ ?_
  · intro k
    exact ((Z.remainder hΩ he).1 _).1.trans (hc k).1.2.2
  · intro k
    have hw := (hc k).2
    rw [← Report.same_width] at hw
    change _ ≤ Z.live Ω (horizon a k) + ε k
    linarith only [hw,((Z.remainder hΩ he).1 (horizon a k)).2,(hc k).1.2.1]

end Zone
end RsaFormal.ForceFront.Saturation
