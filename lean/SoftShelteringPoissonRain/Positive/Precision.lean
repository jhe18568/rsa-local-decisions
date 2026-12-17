import SoftShelteringPoissonRain.Positive.Spatial

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

variable {S : Scene} {Ω C : Set Pose} {z : Point} {r d t ε : ℝ}

/-- For each fixed order and either sign the numerical inputs need
only improve towards their own exact integrals. No common rate in order
or geometry is needed. -/
theorem finite_pair (h : Setup S Ω C z r d) (T : ℝ≥0∞) (hε : 0 < ε)
    {a b : ℕ → ℕ → ℝ}
    (ha : ∀ n k, a n k ≤ plus S Ω C T z r d n)
    (hb : ∀ n k, b n k ≤ minus S Ω C T z r d n)
    (ha' : ∀ n, Tendsto (a n) atTop (nhds (plus S Ω C T z r d n)))
    (hb' : ∀ n, Tendsto (b n) atTop (nhds (minus S Ω C T z r d n))) :
    (∀ n k, hitProb S Ω C T ∈ Icc (a n k) (1 - b n k)) ∧
      ∀ᶠ m : ℕ in atTop, ∃ n ≤ m, ∃ k ≤ m, 1 - a n k - b n k ≤ ε := by
  obtain ⟨hw,_,hl⟩ := bracket h T
  refine ⟨fun n k => ⟨(ha n k).trans (hw n).1,(hw n).2.trans (sub_le_sub_left (hb n k) _)⟩,?_⟩
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds hε)).exists
  have hk := ((tendsto_const_nhds (x := (1:ℝ))).sub (ha' n)).sub (hb' n)
  obtain ⟨k,hk⟩ := (hk.eventually_le_const hn).exists
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop k] with m hm hm'
  exact ⟨n,hm,k,hm',hk⟩

theorem exact_pair (h : Setup S Ω C z r d) (T : ℝ≥0∞) (hε : 0 < ε) :
    ∃ n, gap S Ω C T z r d n ≤ ε ∧
      (∀ i < n, ε < gap S Ω C T z r d i) ∧
      hitProb S Ω C T ∈ Icc (plus S Ω C T z r d n) (1-minus S Ω C T z r d n) := by
  have h₁ := bracket h T
  have h₂ := (h₁.2.2.eventually_le_const hε).exists
  exact ⟨Nat.find h₂,Nat.find_spec h₂,fun _ h => not_le.mp (Nat.find_min h₂ h),h₁.1 _⟩

def waiting (S : Scene) (C : Set Pose) (ω : Sample) :=
  ¬ reached C (positions S (raw ω)) ∧ 0 < liveMass S C (positions S (raw ω))

theorem wait_meas (S : Scene) (hc : MeasurableSet C) : MeasurableSet {ω | waiting S C ω} := by
  have ha : MeasurableSet {z : Sample × Pose | z.2 ∈ leftOver S C (positions S (raw z.1))} := by
    have hg := (legalFuture_meas S).preimage
      (f := fun z : Sample × Pose => (z.1,(z.2,0))) (measurable_fst.prodMk
        (measurable_snd.prodMk measurable_const))
    simp only [leftOver,mem_inter_iff,allowed_mem]
    exact (hc.preimage measurable_snd).inter hg
  have he : MeasurableSet {ω | reached C (positions S (raw ω))} := by
    simp only [reached_iff]; exact struck_meas _ hc
  exact he.compl.inter (measurableSet_lt measurable_const
    (measurable_measure_prodMk_left (ν := poseMeasure) ha))

theorem remainder (h : Setup S Ω C z r d) (ht : 0 < t) :
    hitProb S Ω C ⊤ - hitProb S Ω C (ENNReal.ofReal t) ∈
      Icc 0 ((old Ω t).real {ω | waiting S C ω}) := by
  let A := {ω | struck S C (raw ω)}
  have ha : MeasurableSet A := struck_meas _ h.target
  let B := {ω | waiting S C ω}
  have hb : MeasurableSet B := wait_meas _ h.target
  have he (ω) : conditional S Ω C ω - A.indicator (1 : Sample → ℝ) ω ∈
      Icc 0 (B.indicator (1 : Sample → ℝ) ω) := by
    rw [conditional,fullChance,reached_iff]
    by_cases hx : struck S C (raw ω)
    · simp [hx,A,indicator]
      split <;> norm_num
    · have hp := op_bounds S Ω C (positions S (raw ω))
      have hw := support h (positions S (raw ω))
      by_cases h' : 0 < liveMass S C (positions S (raw ω))
      · simpa [A,B,indicator,waiting,reached_iff,hx,h'] using hp
      · simp [A,B,indicator,waiting,reached_iff,hx,h',hw.1.mpr (nonpos_iff_eq_zero.mp (not_lt.mp h'))]
  have ia : Integrable (A.indicator (1 : Sample → ℝ)) (old Ω t) :=
    (integrable_const (1:ℝ)).indicator ha
  have ib : Integrable (B.indicator (1 : Sample → ℝ)) (old Ω t) :=
    (integrable_const (1:ℝ)).indicator hb
  rw [terminal_eq S h.domain h.target ht.le,current_eq S h.domain h.target ht,
    ← integral_indicator_one ha,← integral_indicator_one hb,
    ← integral_sub (conditional_int S h.domain h.target _) ia]
  exact ⟨integral_nonneg fun ω => (he ω).1,integral_mono
    ((conditional_int S h.domain h.target _).sub ia)
    ib fun ω => (he ω).2⟩

end RsaFormal.ForceFront.Positive
