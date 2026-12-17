import SoftShelteringPoissonRain.Fluctuation.FiniteTime.Partial

/-! # The missing polynomial terms are charged to the same probability gap -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Clock
open Clocks

variable {t : ℝ} {S : Scene} {Ω C : Set Pose} {z : Point} {r d : ℝ}

theorem rows_mono : Monotone Task.choices := fun i j hij l h =>
  (Task.mem_choices l j).mpr (((Task.mem_choices l i).mp h).trans hij)

theorem poly_mono_n (Q S t k) : Monotone fun n => poly Q S t n k :=
  fun _ _ h => Finset.sum_le_sum_of_subset (rows_mono h)

def low (S : Scene) (s : Bool) (Ω C : Set Pose) (t : ℝ) (z : Point) (r d : ℝ) (n k : ℕ) :=
  (poly (query s Ω C z r d) S t n k).toReal

theorem poly_ok (h : Setup S Ω C z r d) (ht : 0 < t) (s n k) :
    poly (query s Ω C z r d) S t n k ≤ (query s Ω C z r d t).mass S n := by
  have hv : (query s Ω C z r d t).Valid := by
    cases s
    · exact miss_valid _ _ _ _ _ _
    · exact hit_valid h.subset _ _ _ _
  have hb : (query s Ω C z r d t).Borel := by
    cases s
    · exact miss_borel h.domain h.target _ _ _ _
    · exact hit_borel h.domain h.target _ _ _ _
  rw [← eliminate (Q := query s Ω C z r d) (t := t) hv hb (query_bounded s Ω C z r d ht)
    (ordered h.domain h.target s z r d) ht]
  exact poly_le ht.le _ _ _ _

theorem low_le (h : Setup S Ω C z r d) (ht : 0 < t) (s n k) :
    low S s Ω C t z r d n k ≤ ((query s Ω C z r d t).mass S n).toReal :=
  ENNReal.toReal_mono (measure_ne_top storm _) (poly_ok h ht s n k)

theorem low_fin (h : Setup S Ω C z r d) (ht : 0 < t) (s n k) :
    poly (query s Ω C z r d) S t n k ≠ ⊤ :=
  ne_top_of_le_ne_top (measure_ne_top storm _) (poly_ok h ht s n k)

theorem low_limit (h : Setup S Ω C z r d) (ht : 0 < t) (s n) :
    Tendsto (low S s Ω C t z r d n) atTop (nhds ((query s Ω C z r d t).mass S n).toReal) := by
  have hv : (query s Ω C z r d t).Valid := by
    cases s
    · exact miss_valid _ _ _ _ _ _
    · exact hit_valid h.subset _ _ _ _
  have hb : (query s Ω C z r d t).Borel := by
    cases s
    · exact miss_borel h.domain h.target _ _ _ _
    · exact hit_borel h.domain h.target _ _ _ _
  exact (ENNReal.tendsto_toReal (measure_ne_top storm _)).comp
    (poly_limit (Q := query s Ω C z r d) (t := t) hv hb (query_bounded s Ω C z r d ht)
      (ordered h.domain h.target s z r d) ht S n)

theorem diagonal_low (h : Setup S Ω C z r d) (ht : 0 < t) (s) {a : ℝ}
    (ha : Tendsto (fun n => ((query s Ω C z r d t).mass S n).toReal) atTop (nhds a)) :
    Tendsto (fun n => low S s Ω C t z r d n n) atTop (nhds a) := by
  rw [tendsto_order]
  constructor
  · intro x hx
    obtain ⟨n,hn⟩ := (ha.eventually (lt_mem_nhds hx)).exists
    filter_upwards [eventually_ge_atTop n,(low_limit h ht s n).eventually
      (lt_mem_nhds hn)] with k hk h'
    exact lt_of_lt_of_le h' (ENNReal.toReal_mono (low_fin h ht s k k) (poly_mono_n _ _ _ _ hk))
  · intro x hx
    exact (ha.eventually (gt_mem_nhds hx)).mono fun i hi => (low_le h ht s i i).trans_lt hi

def band (S : Scene) (Ω C : Set Pose) (t : ℝ) (z : Point) (r d : ℝ) (n : ℕ) : Estimate :=
  ⟨low S false Ω C t z r d n n,1-low S true Ω C t z r d n n⟩

theorem interval (h : Setup S Ω C z r d) (ht : 0 < t) :
    (∀ n, (band S Ω C t z r d n).valid (emptyProb S Ω C (ENNReal.ofReal t))) ∧
    Tendsto (fun n => (band S Ω C t z r d n).width) atTop (nhds 0) := by
  let T := ENNReal.ofReal t
  constructor
  · intro n
    have hv := void_valid h T n
    exact ⟨ENNReal.toReal_nonneg,
      ⟨(low_le h ht false n n).trans hv.2.1.1,
        hv.2.1.2.trans (sub_le_sub_left (low_le h ht true n n) _)⟩,
      sub_le_self _ ENNReal.toReal_nonneg⟩
  · have he := (tendsto_const_nhds (x := (1:ℝ)) |>.sub
      (diagonal_low h ht true (plus_limit h T))).sub (diagonal_low h ht false (minus_limit h T))
    rw [show 1-hitProb S Ω C T-emptyProb S Ω C T = 0 by
      linarith only [prob_sum S h.domain h.target T]] at he
    exact he

end Clock

end RsaFormal.ForceFront.Fluctuation
