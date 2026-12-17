import SoftShelteringPoissonRain.Front.Compensation

/-! # From terminal marks to the mean acceptance count

Finite packing, proved from the open interior-conflict relation, reduces
the generating function to a polynomial. No limit interchanging a derivative
with an uncontrolled series is needed. -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical Topology
namespace RsaFormal.ForceFront.Scene
open Window
variable (S : Scene)

theorem distinct_arrivals :
    ∀ᵐ a ∂process S.window.spacetime, Function.Injective (Prod.snd ∘ a.2) := by
  rw [process_eq]
  exact Measure.ae_smul_measure (tables_distinct _ measurable_snd S.window.no_time_atoms) _

theorem distinct_edges :
    ∀ᵐ a ∂process S.window.spacetime,
      Function.Injective ((fun q : Drop Pose => S.window.right q.1) ∘ a.2) := by
  rw [process_eq]
  apply Measure.ae_smul_measure
  apply tables_distinct _ (S.window.mr.comp measurable_fst)
  intro u
  have e : ((S.window.right ∘ Prod.fst) ⁻¹' {u} : Set (Drop Pose)) =
      (S.window.right ⁻¹' {u}) ×ˢ univ := by ext; simp
  rw [e,spacetime, Measure.prod_prod,S.right_null,zero_mul]

theorem accepted_capacity : ∃ N : ℕ, ∀ᵐ a ∂process S.window.spacetime,
    ∀ B : Set Pose, countIn B (S.rsa a) ≤ N := by
  obtain ⟨N,hN⟩ := S.packing
  refine ⟨N,?_⟩
  filter_upwards [S.distinct_arrivals,S.raw_support] with a ht hs
  intro B
  have hc : compatible S.window.C (S.rsa a) :=
    ((split_greedy S.window.C univ ht (winners S.window.C univ a.2)).mpr rfl).1
  have hl := hN _ hc (fun i => (accepted_inside S.window.C hs univ i).1)
  exact (Finset.card_filter_le _ _).trans ((Finset.card_fin _).trans_le hl)

variable {B : Set Pose}

/-- Clamp only to define a valid mark outside the parameter interval. -/
def discount (hB : MeasurableSet B) (z : ℝ) : Mark Pose where
  val q := if q.1 ∈ B then 1 - min 1 (max 0 z) else 1
  meas := Measurable.ite (hB.preimage measurable_fst) measurable_const measurable_const
  bounds q := by
    split
    · exact ⟨sub_nonneg.mpr (min_le_left _ _),
        sub_le_self _ (le_min zero_le_one (le_max_left _ _))⟩
    · exact ⟨zero_le_one,le_rfl⟩

theorem discount_product (hB : MeasurableSet B) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1)
    (a : Record Pose) : (marks (discount hB z) a).toReal = (1-z) ^ countIn B a := by
  rw [marks,ENNReal.toReal_prod,countIn,← Finset.prod_const,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  rw [ENNReal.toReal_ofReal ((discount hB z).bounds _).1]
  simp [discount,max_eq_right hz.1,min_eq_right hz.2]

/-- Exactly the terminal generating function, including z = 0 and z = 1. -/
theorem terminal_pgf {y : ℝ} (hy : ∀ p ∈ S.F, S.window.right p < y)
    (hB : MeasurableSet B) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    response (discount hB z) y S.window.full =
      ∫ a, (1-z) ^ countIn B (S.rsa a) ∂process S.window.spacetime := by
  have hm : Measurable (fun a => marks (discount hB z) (S.rsa a)) :=
    (marks_meas _).comp S.rsa_meas
  rw [response, S.terminal_table _ hy, ← integral_toReal hm.aemeasurable
    (Filter.Eventually.of_forall fun a =>
      (marks_le_one (discount hB z) (S.rsa a)).trans_lt ENNReal.one_lt_top)]
  simp_rw [discount_product hB hz]

private theorem finite_average {N : ℕ} (hB : MeasurableSet B)
    (hN : ∀ᵐ a ∂process S.window.spacetime, countIn B (S.rsa a) ≤ N) (f : ℕ → ℝ) :
    (∫ a, f (countIn B (S.rsa a)) ∂process S.window.spacetime) =
      ∑ k ∈ Finset.range (N+1),
        (process S.window.spacetime).real {a | countIn B (S.rsa a) = k} * f k := by
  let D (k : ℕ) := {a | countIn B (S.rsa a) = k}
  have hm (k) : MeasurableSet (D k) :=
    measurableSet_eq_fun ((countIn_meas hB).comp S.rsa_meas) measurable_const
  have hi (k) : Integrable ((D k).indicator fun _ => f k) (process S.window.spacetime) :=
    (integrable_const _).indicator (hm k)
  trans ∫ a, ∑ k ∈ Finset.range (N+1), (D k).indicator (fun _ => f k) a
    ∂process S.window.spacetime
  · apply integral_congr_ae
    filter_upwards [hN] with a ha
    simp [D,indicator,Finset.mem_range,Nat.lt_succ_of_le ha]
  · rw [integral_finsetSum _ (fun k _ => hi k)]
    exact Finset.sum_congr rfl fun k _ => integral_indicator_const _ (hm k)

theorem terminal_derivative {y : ℝ} (hy : ∀ p ∈ S.F, S.window.right p < y)
    (hB : MeasurableSet B) :
    HasDerivWithinAt (fun z => response (discount hB z) y S.window.full)
      (-(∫ p in B, S.intensity p ∂S.window.μ)) (Ici 0) 0 := by
  obtain ⟨N,hN⟩ := S.accepted_capacity
  have ha := S.finite_average hB (hN.mono fun _ h => h B)
  let w (k : ℕ) := (process S.window.spacetime).real {a | countIn B (S.rsa a) = k}
  let poly (z : ℝ) := ∑ k ∈ Finset.range (N+1), w k * (1-z)^k
  have hp {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
      response (discount hB z) y S.window.full = poly z :=
    (S.terminal_pgf hy hB hz).trans (ha fun k => (1-z)^k)
  have hd : HasDerivAt poly (∑ k ∈ Finset.range (N+1), -(w k * k)) 0 := by
    apply HasDerivAt.fun_sum (A := fun k z => w k * (1-z)^k) (A' := fun k => -(w k * k))
    intro k _
    simpa using ((((hasDerivAt_id' (0 : ℝ)).const_sub 1).pow k).const_mul (w k))
  rw [← S.expected_count hB, ha (fun k => (k : ℝ)), ← Finset.sum_neg_distrib]
  apply hd.hasDerivWithinAt.congr_of_eventuallyEq _ (hp ⟨le_rfl,zero_le_one⟩)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))] with z hl hu
  exact hp ⟨hl,hu.le⟩

end RsaFormal.ForceFront.Scene
