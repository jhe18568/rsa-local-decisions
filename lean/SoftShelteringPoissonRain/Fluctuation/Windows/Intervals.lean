import SoftShelteringPoissonRain.Fluctuation.Windows.Indicators

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

variable {S : Scene} {Ω C D : Set Pose} {T : ℝ≥0∞} {z : Point} {r d ε : ℝ}

structure Estimate where
  lo : ℝ
  hi : ℝ

def Estimate.valid (b : Estimate) (x : ℝ) :=
  0 ≤ b.lo ∧ x ∈ Icc b.lo b.hi ∧ b.hi ≤ 1

def Estimate.clip (b : Estimate) : Estimate := ⟨max 0 b.lo,min 1 b.hi⟩

def Estimate.width (b : Estimate) := b.hi - b.lo

def Estimate.mid (b : Estimate) := (b.lo+b.hi)/2

def subtract (a b u : Estimate) : Estimate :=
  ⟨u.lo-a.hi*b.hi,u.hi-a.lo*b.lo⟩

def voidBand (S : Scene) (Ω C : Set Pose) (T : ℝ≥0∞) (z : Point) (r d : ℝ) (n : ℕ) : Estimate :=
  ⟨minus S Ω C T z r d n,1-plus S Ω C T z r d n⟩

theorem clipped {a : Estimate} {x} (h : x ∈ Icc a.lo a.hi) (hx : x ∈ Icc (0:ℝ) 1) :
    a.clip.valid x ∧ a.clip.width ≤ a.width :=
  ⟨⟨le_max_left _ _,(Report.in_unit hx h).1,min_le_left _ _⟩,(Report.in_unit hx h).2⟩

theorem void_valid (h : Setup S Ω C z r d) (T) (n) :
    (voidBand S Ω C T z r d n).valid (emptyProb S Ω C T) :=
  ⟨ENNReal.toReal_nonneg,⟨minus_le _ h.subset _ _ _ _ _,by
    change _ ≤ 1 - plus S Ω C T z r d n
    linarith only [prob_sum S h.domain h.target T,plus_le S h.subset T z r d n]⟩,
    sub_le_self _ ENNReal.toReal_nonneg⟩

theorem void_limit (h : Setup S Ω C z r d) (T) :
    Tendsto (fun n => (voidBand S Ω C T z r d n).width) atTop (nhds 0) := (bracket h T).2.2

theorem empty_initial (h : Setup S Ω C z r d) {t} (ht : 0 < t) :
    (voidBand S Ω C (ENNReal.ofReal t) z r d 0).lo = Real.exp (-(poseMeasure.real C*t)) ∧
    (voidBand S Ω C (ENNReal.ofReal t) z r d 0).hi = 1 := by
  let T := ENNReal.ofReal t
  let Q := miss Ω C T z r d
  have hA : Q.A = space C ∩ earlier t := by simp only [Q,miss,T,active_finite ht]
  have hp := empty_by (Q := Q) trivial ht.le hA h.bounded.measure_lt_top.ne S
  change (Q.mass S 0).toReal = _ ∧ 1 - plus S Ω C T z r d 0 = _
  rw [mass_zero (Q := Q) (h.negative _).valid (h.negative _).borel,hp,noArrival,
    ENNReal.toReal_ofReal (Real.exp_pos _).le,plus_zero_order h,sub_zero]
  exact ⟨rfl,rfl⟩

theorem subtract_bound (ho : MeasurableSet Ω) (hc : MeasurableSet C) (hd : MeasurableSet D)
    {a b u : Estimate} (ha : a.valid (emptyProb S Ω C T)) (hb : b.valid (emptyProb S Ω D T))
    (hu : u.valid (emptyProb S Ω (C ∪ D) T)) :
    K S Ω C D T ∈ Icc (subtract a b u).lo (subtract a b u).hi ∧
    (subtract a b u).width ≤ u.width + a.width + b.width := by
  rw [union_formula S ho hc hd]
  have h₁ := mul_le_mul ha.2.1.2 hb.2.1.2 measureReal_nonneg (ha.1.trans ha.2.1.1 |>.trans ha.2.1.2)
  have h₂ := mul_le_mul ha.2.1.1 hb.2.1.1 hb.1 measureReal_nonneg
  refine ⟨⟨sub_le_sub hu.2.1.1 h₁,sub_le_sub hu.2.1.2 h₂⟩,?_⟩
  have ha' := sub_nonneg.mpr (ha.2.1.1.trans ha.2.1.2)
  have hb' := sub_nonneg.mpr (hb.2.1.1.trans hb.2.1.2)
  unfold Estimate.width subtract
  dsimp
  linarith only [mul_le_mul_of_nonneg_left hb.2.2 ha',
    mul_le_mul_of_nonneg_right (ha.2.1.1.trans (ha.2.1.2.trans ha.2.2)) hb']

theorem midpoint_error {b : Estimate} {x : ℝ} (hx : x ∈ Icc b.lo b.hi) :
    |b.mid - x| ≤ b.width / 2 := by
  rw [abs_le,Estimate.width,Estimate.mid]
  constructor <;> linarith [hx.1,hx.2]

theorem three_windows (ho : MeasurableSet Ω) (hc : MeasurableSet C) (hd : MeasurableSet D)
    {a b u : Estimate} (ha : a.valid (emptyProb S Ω C T)) (hb : b.valid (emptyProb S Ω D T))
    (hu : u.valid (emptyProb S Ω (C ∪ D) T))
    (ea : a.width ≤ ε) (eb : b.width ≤ ε) (eu : u.width ≤ ε) :
    |(subtract a b u).mid - K S Ω C D T| ≤ 3/2*ε := by
  obtain ⟨hp,hw⟩ := subtract_bound ho hc hd ha hb hu
  exact (midpoint_error hp).trans (by linarith)

theorem all_target (h : Setup S Ω Ω z r d) (hp : 0 < poseMeasure Ω) :
    emptyProb S Ω Ω ⊤ = 0 := by
  have he := loss_iff h hp MeasurableSet.empty Bornology.isBounded_empty
    (empty_subset _) (by simp)
  by_contra hn
  obtain ⟨n,hn,hj⟩ := he.mp (lt_of_le_of_ne measureReal_nonneg (Ne.symm hn))
  have hh : killers S Ω ∅ n = ∅ := by
    exact eq_empty_iff_forall_notMem.mpr fun _ hx => hx.1 ⟨0,hn⟩
  rw [hh,measure_empty] at hj
  exact lt_irrefl _ hj

/-- A concrete positive-disk domain, two identical targets and sound
but unclipped lower endpoints. The alleged covariance upper bound fails. -/
theorem negative_endpoint (he : 0 < ε) :
    ∃ (S : Scene) (C : Set Pose), MeasurableSet C ∧ Bornology.IsBounded C ∧
      0 < poseMeasure C ∧ emptyProb S C C ⊤ ∈ Icc (-ε) 0 ∧ emptyProb S C (C ∪ C) ⊤ = 0 ∧
      (subtract ⟨-ε,0⟩ ⟨-ε,0⟩ ⟨0,0⟩).hi < K S C C C ⊤ := by
  let U := shape Disk.K Disk.compact Disk.solid
  let B := Round.ball 0 (1/2)
  have h₀ : Setup U plane B 0 (1/2) 1 := Round.setup rfl _
  have h : Setup U B B 0 (1/2) 1 := ⟨h₀.target,turns_of_bounded h₀.bounded,h₀.target,Subset.rfl,
    h₀.encloses,h₀.reach,h₀.radius,h₀.distance⟩
  have hp : 0 < poseMeasure B := by
    unfold B
    rw [Round.ball_mass _ (by norm_num)]
    positivity
  have hz := all_target h hp
  refine ⟨U,B,h.target,h.bounded,hp,?_,?_,?_⟩
  · rw [hz]; exact ⟨by linarith,le_rfl⟩
  · rwa [union_self]
  · rw [union_formula U h.target h.target h.target,union_self,hz,subtract]
    dsimp; nlinarith

end RsaFormal.ForceFront.Fluctuation
