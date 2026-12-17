import SoftShelteringPoissonRain.Positive.First

/-! # Two positive series for any measurable target, at finite time and at saturation -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

variable {S : Scene} {Ω C : Set Pose} {z : Point} {r d : ℝ} {t : ℝ≥0∞}

theorem plus_eq (h : Setup S Ω C z r d) (t) :
    storm (hitEvent S Ω C t) = ∫⁻ x in C, ∫⁻ s in limitTimes t,
      (afterFirst S Ω C t z r d (x,s)).H S ∂volume ∂poseMeasure := by
  rw [← hit_price S Ω C t z r d,Task.recursion (hit_valid h.subset _ _ _ _)
    (hit_borel h.domain h.target _ _ _ _) (h.head t) h.bounded,
    tsum_eq_single 0,hit_weight]
  · simp only [notMem_empty,false_and,exists_false,ite_false,zero_add]
    exact first_integral S h.domain h.target t z r d ((first_family S h.domain h.target t z r d).H S)
  · exact fun k hk => hit_skip S Ω C t z r d (Nat.pos_of_ne_zero hk) _

theorem plus_step (h : Setup S Ω C z r d) (t) (n : ℕ) :
    (hit Ω C t z r d).mass S (n+1) = ∫⁻ x in C, ∫⁻ s in limitTimes t,
      (afterFirst S Ω C t z r d (x,s)).mass S n ∂volume ∂poseMeasure := by
  rw [Task.budget (hit_valid h.subset _ _ _ _) (hit_borel h.domain h.target _ _ _ _),
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ _)),hit_weight]
  · simp only [notMem_empty,false_and,exists_false,ite_false,zero_add,Nat.add_sub_cancel]
    exact first_integral S h.domain h.target t z r d
      ((first_family S h.domain h.target t z r d).mass S n)
  · exact fun k _ hk => hit_skip S Ω C t z r d (Nat.pos_of_ne_zero hk) _

def plus (S : Scene) (Ω C : Set Pose) (t : ℝ≥0∞) (z : Point) (r d : ℝ) (n : ℕ) :=
  ((hit Ω C t z r d).mass S n).toReal

def minus (S : Scene) (Ω C : Set Pose) (t : ℝ≥0∞) (z : Point) (r d : ℝ) (n : ℕ) :=
  ((miss Ω C t z r d).mass S n).toReal

def gap (S : Scene) (Ω C : Set Pose) (t : ℝ≥0∞) (z : Point) (r d : ℝ) (n : ℕ) :=
  1 - plus S Ω C t z r d n - minus S Ω C t z r d n

theorem plus_mono (S : Scene) (Ω C t z r d) : Monotone (plus S Ω C t z r d) :=
  fun _ _ h => ENNReal.toReal_mono (measure_ne_top storm _) ((hit Ω C t z r d).mass_mono S h)

theorem minus_mono (S : Scene) (Ω C t z r d) : Monotone (minus S Ω C t z r d) :=
  fun _ _ h => ENNReal.toReal_mono (measure_ne_top storm _) ((miss Ω C t z r d).mass_mono S h)

theorem gap_anti (S : Scene) (Ω C t z r d) : Antitone (gap S Ω C t z r d) :=
  fun _ _ h => sub_le_sub (sub_le_sub_left (plus_mono S Ω C t z r d h) _)
    (minus_mono S Ω C t z r d h)

theorem plus_le (S : Scene) (hs : C ⊆ Ω) (t z r d n) :
    plus S Ω C t z r d n ≤ hitProb S Ω C t :=
  ENNReal.toReal_mono (measure_ne_top storm _) ((Task.mass_le
    (hit_valid hs t z r d) S n).trans_eq (hit_price _ _ _ _ _ _ _))

theorem minus_le (S : Scene) (hs : C ⊆ Ω) (t z r d n) :
    minus S Ω C t z r d n ≤ emptyProb S Ω C t :=
  ENNReal.toReal_mono (measure_ne_top storm _) ((Task.mass_le
    (miss_valid Ω C t z r d) S n).trans_eq (miss_price _ hs _ _ _ _))

theorem plus_limit (h : Setup S Ω C z r d) (t) :
    Tendsto (plus S Ω C t z r d) atTop (nhds (hitProb S Ω C t)) := by
  have hl := Task.mass_limit_of (Q := hit Ω C t z r d) (S := S)
    ((h.hit_finite t).mono fun _ h' => (hit_iff _ _ _ _ _ _ _ _).trans h')
  rw [hit_price] at hl
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hl

theorem minus_limit (h : Setup S Ω C z r d) (t) :
    Tendsto (minus S Ω C t z r d) atTop (nhds (emptyProb S Ω C t)) := by
  have hl := Task.converges (h.negative t) h.domain h.turns (add_nonneg h.radius h.distance) h.distance
  rw [miss_price _ h.subset] at hl
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hl

theorem bracket (h : Setup S Ω C z r d) (t) :
    (∀ n, hitProb S Ω C t ∈ Icc (plus S Ω C t z r d n) (1 - minus S Ω C t z r d n)) ∧
    Antitone (gap S Ω C t z r d) ∧ Tendsto (gap S Ω C t z r d) atTop (nhds 0) := by
  have he := prob_sum S h.domain h.target t
  refine ⟨fun n => ⟨plus_le S h.subset _ _ _ _ _,?_⟩,gap_anti _ _ _ _ _ _ _,?_⟩
  · linarith only [he,minus_le S h.subset t z r d n]
  · have hl := (tendsto_const_nhds (x := (1:ℝ)) |>.sub (plus_limit h t)).sub (minus_limit h t)
    rw [show 1 - hitProb S Ω C t - emptyProb S Ω C t = 0 by linarith] at hl
    exact hl

end RsaFormal.ForceFront.Positive
