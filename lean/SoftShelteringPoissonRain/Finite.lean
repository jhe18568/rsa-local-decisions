import SoftShelteringPoissonRain.Cloud
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal

namespace SoftShelteringPoissonRain

/-! ## Conditional arrays, deletion identities and chronological acceptance

The spatial conflict relation is an input. Neither the rigid-motion group nor
the infinite product process is needed to integrate out one or two marks. -/

/-- Conditional law of the array given its length. -/
abbrev iidArray {X : Type*} [MeasurableSpace X] (μ : Measure X) (n : ℕ) :=
  Measure.pi (fun _ : Fin n => μ)

/-- Count probabilities, including the degenerate case of zero intensity. -/
def poissonWeight (M : ℝ≥0) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-M) * (M : ℝ)^n / n.factorial)

theorem weight_pgf (M : ℝ≥0) (b : ℝ) (hb : 0 ≤ b) :
    ∑' n, poissonWeight M n * ENNReal.ofReal b ^ n =
      ENNReal.ofReal (Real.exp ((M : ℝ)*(b-1))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ((M : ℝ)*b)).mul_left (Real.exp (-M))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add,
    show -(M : ℝ) + M*b = M*(b-1) by ring] at h
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h.summable]
  congr 1
  funext n
  rw [poissonWeight, ← ENNReal.ofReal_pow hb, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_pow]
  ring

theorem weight_sum (M : ℝ≥0) : ∑' n, poissonWeight M n = 1 := by
  simpa using weight_pgf M 1 zero_le_one

private theorem weight_succ (M : ℝ≥0) (n : ℕ) :
    poissonWeight M (n+1) * (n+1 : ℕ) = M * poissonWeight M n := by
  unfold poissonWeight
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul M.coe_nonneg]
  congr 1
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

variable {X : Type*} [MeasurableSpace X]

/-- The Poisson mixture of i.i.d. arrays with total intensity M. -/
def rain (M : ℝ≥0) (μ : Measure X) : Measure (Cloud X) :=
  Measure.sum fun n => poissonWeight M n • (iidArray μ n).map (Sigma.mk n)

instance rainProbability (M : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (rain M μ) where
  measure_univ := by
    simp only [rain, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
      Measure.map_apply (measurable_layer _) MeasurableSet.univ, preimage_univ, measure_univ,
      smul_eq_mul, mul_one, weight_sum]

theorem rain_lintegral (M : ℝ≥0) (μ : Measure X) {f : Cloud X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, f a ∂rain M μ = ∑' n, poissonWeight M n *
      ∫⁻ x, f ⟨n,x⟩ ∂iidArray μ n := by
  simp only [rain, lintegral_sum_measure, lintegral_smul_measure,
    lintegral_map hf (measurable_layer _), smul_eq_mul]

/-- Sum over all distinguished coordinates, passing the deleted array to the callback. -/
def deletionSum (f : ∀ n : ℕ, X × (Fin n → X) → ℝ≥0∞) : Cloud X → ℝ≥0∞
  | ⟨0, _⟩ => 0
  | ⟨n+1, x⟩ => ∑ i : Fin (n+1), f n (x i, fun j => x (i.succAbove j))

private theorem measurable_deletionSum {f : ∀ n : ℕ, X × (Fin n → X) → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) : Measurable (deletionSum f) := by
  apply measurable_on_layers
  intro n
  cases n with
  | zero => exact measurable_const
  | succ n =>
    exact Finset.measurable_fun_sum _ fun i _ => (hf n).comp
      (MeasurableEquiv.piFinSuccAbove (fun _ => X) i).measurable

private theorem delete_layer (μ : Measure X) [IsProbabilityMeasure μ]
    {n : ℕ} {f : X × (Fin n → X) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, ∑ i : Fin (n+1), f (x i, fun j => x (i.succAbove j)) ∂iidArray μ (n+1)) =
    (n+1 : ℕ) * ∫⁻ q, ∫⁻ y, f (q,y) ∂iidArray μ n ∂μ := by
  rw [lintegral_finsetSum (f := fun (i : Fin (n+1)) (x : Fin (n+1) → X) =>
    f (x i, fun j => x (i.succAbove j))) Finset.univ
    (fun i _ => hf.comp (MeasurableEquiv.piFinSuccAbove (fun _ => X) i).measurable)]
  have he (i : Fin (n+1)) :
      (∫⁻ x, f (x i, fun j => x (i.succAbove j)) ∂iidArray μ (n+1)) =
      ∫⁻ q, ∫⁻ y, f (q,y) ∂iidArray μ n ∂μ :=
    ((measurePreserving_piFinSuccAbove (fun _ => μ) i).lintegral_comp hf).trans
      (lintegral_prod f hf.aemeasurable)
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Reduced one-mark Mecke (and hence Campbell) for arbitrary nonnegative
measurable callbacks. The intensity of the fresh mark is M times μ. -/
theorem mecke_one (M : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ]
    (f : ∀ n : ℕ, X × (Fin n → X) → ℝ≥0∞) (hf : ∀ n, Measurable (f n)) :
    (∫⁻ a, deletionSum f a ∂rain M μ) =
      M * ∫⁻ q, ∫⁻ a, f a.1 (q,a.2) ∂rain M μ ∂μ := by
  rw [rain_lintegral M μ (measurable_deletionSum hf)]
  rw [tsum_eq_zero_add' (f := fun n : ℕ => poissonWeight M n *
    ∫⁻ x, deletionSum f ⟨n,x⟩ ∂iidArray μ n) ENNReal.summable]
  simp only [deletionSum, lintegral_zero, mul_zero, zero_add]
  have hq (q : X) : Measurable (fun a : Cloud X => f a.1 (q,a.2)) :=
    measurable_on_layers fun n => (hf n).comp measurable_prodMk_left
  simp_rw [rain_lintegral M μ (hq _)]
  rw [lintegral_tsum (f := fun n (q : X) => poissonWeight M n *
      ∫⁻ x, f n (q,x) ∂iidArray μ n)
      (fun n => (measurable_const.mul (hf n).lintegral_prod_right').aemeasurable),
    ← ENNReal.tsum_mul_left]
  congr 1
  funext n
  rw [delete_layer μ (hf n), ← mul_assoc, weight_succ, mul_assoc,
    lintegral_const_mul _ (hf n).lintegral_prod_right']


/-- Campbell's intensity formula, obtained by ignoring the deleted configuration. -/
theorem campbell (M : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ a, ∑ i, f (a.2 i) ∂rain M μ) = M * ∫⁻ q, f q ∂μ := by
  let F (n : ℕ) (z : X × (Fin n → X)) := f z.1
  have e (a : Cloud X) : (∑ i, f (a.2 i)) = deletionSum F a := by
    rcases a with ⟨n,x⟩
    cases n <;> simp [F, deletionSum]
  simp_rw [e]
  rw [mecke_one M μ F (fun _ => hf.comp measurable_fst)]
  simp [F]

/-- Sum over ordered pairs of distinct coordinates. The second index ranges over
the array left by the first deletion, so diagonal pairs never appear. -/
def pairDeletionSum (f : ∀ n : ℕ, X × (X × (Fin n → X)) → ℝ≥0∞) : Cloud X → ℝ≥0∞ :=
  deletionSum fun n z => deletionSum (fun k w => f k (z.1,w)) ⟨n,z.2⟩

/-- Reduced two-mark Mecke. Two successive factorial cancellations supply M². -/
theorem mecke_two (M : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ]
    (f : ∀ n : ℕ, X × (X × (Fin n → X)) → ℝ≥0∞) (hf : ∀ n, Measurable (f n)) :
    (∫⁻ a, pairDeletionSum f a ∂rain M μ) =
      (M : ℝ≥0∞)^2 * ∫⁻ q, ∫⁻ r, ∫⁻ a, f a.1 (q,r,a.2) ∂rain M μ ∂μ ∂μ := by
  let h (n : ℕ) (z : X × (Fin n → X)) :=
    deletionSum (fun k w => f k (z.1,w)) ⟨n,z.2⟩
  have hm (n : ℕ) : Measurable (h n) := by
    cases n with
    | zero => exact measurable_const
    | succ n =>
      exact Finset.measurable_fun_sum _ fun i _ => (hf n).comp
        (measurable_fst.prodMk
          ((MeasurableEquiv.piFinSuccAbove (fun _ => X) i).measurable.comp measurable_snd))
  change (∫⁻ a, deletionSum h a ∂rain M μ) = _
  rw [mecke_one M μ h hm]
  simp only [h]
  have h1 (q : X) := mecke_one M μ (fun n z => f n (q,z))
    (fun n => (hf n).comp measurable_prodMk_left)
  simp_rw [h1]
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, sq, mul_assoc]

/-- Campbell's factorial intensity on ordered distinct pairs, with no residual-cloud input. -/
theorem campbell_two (M : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X × X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ a, pairDeletionSum (fun _ z => f (z.1,z.2.1)) a ∂rain M μ) =
      (M : ℝ≥0∞)^2 * ∫⁻ q, ∫⁻ r, f (q,r) ∂μ ∂μ := by
  simpa using mecke_two M μ (fun _ z => f (z.1,z.2.1))
    (fun _ => hf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))

/-- Exact void probability for a measurable subwindow. -/
theorem rain_void (M : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ]
    {D : Set X} (hD : MeasurableSet D) :
    rain M μ (voidEvent D) = ENNReal.ofReal (Real.exp (-(M : ℝ) * μ.real D)) := by
  have hpre (n : ℕ) : Sigma.mk (β := fun n => Fin n → X) n ⁻¹' voidEvent D =
      univ.pi (fun _ => Dᶜ) := by ext; simp [voidEvent, Set.pi]
  simp only [rain, Measure.sum_apply _ (void_meas hD), Measure.smul_apply,
    Measure.map_apply (measurable_layer _) (void_meas hD), hpre, iidArray,
    Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ Dᶜ), weight_pgf M _ ENNReal.toReal_nonneg]
  change ENNReal.ofReal (Real.exp ((M : ℝ)*(μ.real Dᶜ-1))) = _
  rw [measureReal_compl hD, probReal_univ]
  ring_nf


/-- Normalize the reference spacetime-pose volume of a finite window. -/
def uniformWindow (ν : Measure X) (W : Set X) : Measure X := (ν W)⁻¹ • ν.restrict W

theorem uniformWindow_probability (ν : Measure X) (W : Set X) (h0 : ν W ≠ 0)
    (hfin : ν W ≠ ∞) : IsProbabilityMeasure (uniformWindow ν W) := by
  constructor
  simp [uniformWindow, ENNReal.inv_mul_cancel h0 hfin]

/-- Earlier accepted proposals block a proposal precisely when the ordered pair
(candidate, earlier proposal) belongs to H. For atomless times, ties have probability zero. -/
def ValidHistory (time : X → ℝ) (H : Set (X × X)) {I : Type*} (x : I → X)
    (b : I → Bool) : Prop :=
  ∀ i, b i = true ↔ ∀ j, time (x j) < time (x i) → (x i,x j) ∈ H → b j ≠ true

omit [MeasurableSpace X] in
theorem finite_time_order (time : X → ℝ) {I : Type*} [Finite I] (x : I → X) :
    WellFounded (fun j i => time (x j) < time (x i)) := by
  let r (i j : I) := time (x i) < time (x j)
  let : IsTrans I r := ⟨fun _ _ _ => lt_trans⟩
  let : Std.Irrefl r := ⟨fun _ => lt_irrefl _⟩
  exact Finite.wellFounded_of_trans_of_irrefl r

omit [MeasurableSpace X] in
/-- The greedy acceptance equations have a unique solution on each finite history. -/
theorem validHistory_unique (time : X → ℝ) (H : Set (X × X)) {I : Type*} [Finite I] (x : I → X) :
    ∃! b, ValidHistory time H x b := by
  classical
  let w := finite_time_order time x
  let F (i : I) (b : ∀ j : I, time (x j) < time (x i) → Bool) :=
    decide (∀ j h, (x i,x j) ∈ H → b j h ≠ true)
  let b := w.fix F
  have hb : ValidHistory time H x b := by
    intro i
    conv_lhs => rw [show b i = F i (fun j _ => b j) from w.fix_eq F i]
    simp [F]
  refine ⟨b,hb,fun d hd => funext fun i => ?_⟩
  induction i using w.induction with
  | h i ih =>
    apply Bool.eq_iff_iff.mpr
    rw [hd i, hb i]
    exact forall_congr' fun j => forall_congr' fun lt => by rw [ih j lt]

/-- Rejection of a probe by at least one accepted mark in its earlier blocker set Q. -/
def removed (time : X → ℝ) (H : Set (X × X)) (Q : Set X) : Set (Cloud X) :=
  {a | ∃ b, ValidHistory time H a.2 b ∧ ∃ i, a.2 i ∈ Q ∧ b i = true}

/-- Joint measurability of actual greedy rejection for a measurable family
of blocker sets Q indexed by the probe. -/
theorem removed_joint_meas {Y : Type*} [MeasurableSpace Y] {time : X → ℝ}
    (ht : Measurable time) {H : Set (X × X)} (hH : MeasurableSet H)
    {Q : Set (Y × X)} (hQ : MeasurableSet Q) :
    MeasurableSet {z : Y × Cloud X | z.2 ∈ removed time H (Prod.mk z.1 ⁻¹' Q)} := by
  apply measurable_cloud_sections
  intro n
  change MeasurableSet {z : Y × (Fin n → X) | ∃ b, ValidHistory time H z.2 b ∧
    ∃ i, (z.1,z.2 i) ∈ Q ∧ b i = true}
  apply measurableSet_setOfPred.mpr
  apply Measurable.exists
  intro b
  refine Measurable.and (Measurable.forall fun i => ?_) (Measurable.exists fun i => ?_)
  · apply Measurable.iff measurable_const
    refine Measurable.forall fun j => Measurable.imp ?_ (Measurable.imp ?_ measurable_const)
    · exact (measurableSet_lt (ht.comp ((measurable_pi_apply j).comp measurable_snd))
        (ht.comp ((measurable_pi_apply i).comp measurable_snd))).mem
    · exact hH.mem.comp (((measurable_pi_apply i).comp measurable_snd).prodMk
        ((measurable_pi_apply j).comp measurable_snd))
  · exact (hQ.mem.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).and
      measurable_const

theorem removed_meas {time : X → ℝ} (ht : Measurable time)
    {H : Set (X × X)} (hH : MeasurableSet H) {Q : Set X} (hQ : MeasurableSet Q) :
    MeasurableSet (removed time H Q) := by
  have h := removed_joint_meas ht hH
    (hQ.preimage (measurable_snd (α := Unit)))
  exact h.preimage (measurable_prodMk_left (x := ()))

/-- Marks whose presence would invalidate the candidate as a unique earliest
blocker of the probe or as an accepted arrival in the exterior process. -/
def danger (time : X → ℝ) (H : Set (X × X)) (Q : Set X) : Set (X × X) :=
  {z | time z.2 ≤ time z.1 ∧ (z.2 ∈ Q ∨ z ∈ H)}

private theorem danger_meas {time : X → ℝ} (ht : Measurable time)
    {H : Set (X × X)} (hH : MeasurableSet H) {Q : Set X} (hQ : MeasurableSet Q) :
    MeasurableSet (danger time H Q) :=
  (measurableSet_le (ht.comp measurable_snd) (ht.comp measurable_fst)).inter
    ((hQ.preimage measurable_snd).union hH)


private def witnessSet (Q : Set X) (D : Set (X × X)) (n : ℕ) : Set (X × (Fin n → X)) :=
  {z | z.1 ∈ Q ∧ ∀ i, (z.1,z.2 i) ∉ D}

private theorem witness_meas {Q : Set X} (hQ : MeasurableSet Q) {D : Set (X × X)}
    (hD : MeasurableSet D) (n : ℕ) : MeasurableSet (witnessSet Q D n) := by
  apply measurableSet_setOfPred.mpr
  exact (hQ.mem.comp measurable_fst).and (Measurable.forall fun i =>
    hD.compl.mem.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))

omit [MeasurableSpace X] in
private theorem witness_implies_removed (time : X → ℝ) (H : Set (X × X)) (Q : Set X)
    (a : Cloud X) :
    deletionSum (fun n => (witnessSet Q (danger time H Q) n).indicator 1) a ≤
      (removed time H Q).indicator 1 a := by
  classical
  obtain ⟨n,x⟩ := a
  cases n with
  | zero => exact bot_le
  | succ n =>
    let D := danger time H Q
    let z (i : Fin (n+1)) := (x i,fun j => x (i.succAbove j))
    let W := witnessSet Q D n
    change ∑ i, W.indicator 1 (z i) ≤ _
    by_cases h : ∃ i, z i ∈ W
    · obtain ⟨i,hi⟩ := h
      obtain ⟨hiQ,hclear⟩ := hi
      have clear (j : Fin (n+1)) (hji : j ≠ i) : (x i,x j) ∉ D := by
        obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hji
        exact hclear k
      have unique (j : Fin (n+1)) (hji : j ≠ i) : z j ∉ W := by
        intro hj
        rcases le_total (time (x j)) (time (x i)) with lt | lt
        · exact clear j hji ⟨lt,Or.inl hj.1⟩
        · obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hji.symm
          apply hj.2 k
          change (x j,x (j.succAbove k)) ∈ D
          rw [hk]
          exact ⟨lt,Or.inl hiQ⟩
      obtain ⟨b,hb,_⟩ := validHistory_unique time H x
      have hra : (⟨n+1,x⟩ : Cloud X) ∈ removed time H Q := by
        refine ⟨b,hb,i,hiQ,(hb i).mpr ?_⟩
        intro j htime hcol
        have hji : j ≠ i := fun eq => (lt_irrefl _) (eq ▸ htime)
        exact (clear j hji ⟨htime.le,Or.inr hcol⟩).elim
      rw [Finset.sum_eq_single i (fun j _ hji => indicator_of_notMem (unique j hji) _)
        (fun hh => (hh (Finset.mem_univ i)).elim),indicator_of_mem (show z i ∈ W from ⟨hiQ,hclear⟩),indicator_of_mem hra]
      rfl
    · rw [Finset.sum_eq_zero (fun i _ => indicator_of_notMem (fun hi => h ⟨i,hi⟩) _)]
      exact bot_le

/-- A finite-window depth-one bound for the true greedy rejection probability. Its
integrand is the exact Poisson void probability for the union of the probe's
earlier blockers and the witness's earlier blockers, under the given mark law. -/
theorem finite_window_one_witness (M : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ]
    {time : X → ℝ} (ht : Measurable time) {H : Set (X × X)} (hH : MeasurableSet H)
    {Q : Set X} (hQ : MeasurableSet Q) :
    (M : ℝ) * (∫ q in Q, Real.exp (-(M : ℝ) *
      μ.real (Prod.mk q ⁻¹' danger time H Q)) ∂μ) ≤ (rain M μ).real (removed time H Q) := by
  classical
  let D := danger time H Q
  have hD := danger_meas ht hH hQ
  let f (n : ℕ) := (witnessSet Q D n).indicator (1 : X × (Fin n → X) → ℝ≥0∞)
  have hf n : Measurable (f n) := measurable_one.indicator (witness_meas hQ hD n)
  have hbound := lintegral_mono (μ := rain M μ) (witness_implies_removed time H Q)
  rw [lintegral_indicator_one (removed_meas ht hH hQ)] at hbound
  change (∫⁻ a, deletionSum f a ∂rain M μ) ≤ _ at hbound
  rw [mecke_one M μ f hf] at hbound
  let v (q : X) := Real.exp (-(M : ℝ) * μ.real (Prod.mk q ⁻¹' D))
  have hinner (q : X) : (∫⁻ a : Cloud X, f a.1 (q,a.2) ∂rain M μ) =
      Q.indicator (fun q => ENNReal.ofReal (v q)) q := by
    by_cases hq : q ∈ Q
    · rw [indicator_of_mem hq]
      have he (a : Cloud X) : f a.1 (q,a.2) =
          (voidEvent (Prod.mk q ⁻¹' D)).indicator 1 a := by
        simp [f,witnessSet,voidEvent,Set.indicator, hq]
      simp_rw [he]
      rw [lintegral_indicator_one (void_meas (hD.preimage measurable_prodMk_left))]
      exact rain_void M μ (hD.preimage measurable_prodMk_left)
    · simp [f,witnessSet,Set.indicator,hq]
  simp_rw [hinner] at hbound
  rw [lintegral_indicator hQ] at hbound
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hbound
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at hreal
  change (M : ℝ) * (∫ q in Q, v q ∂μ) ≤ _
  have hv : Measurable v := (measurable_const.mul
    (measurable_measure_prodMk_left (ν := μ) hD).ennreal_toReal).exp
  have he := integral_toReal (μ := μ.restrict Q) hv.ennreal_ofReal.aemeasurable
    (Filter.Eventually.of_forall (fun q => ENNReal.ofReal_lt_top (r := v q)))
  have hvpos (q : X) : 0 ≤ v q := (Real.exp_pos _).le
  simpa only [measureReal_def, ← he,ENNReal.toReal_ofReal (hvpos _)] using hreal


/-- The earlier marks capable of blocking the first component. -/
def priorBlock (time : X → ℝ) (H : Set (X × X)) : Set (X × X) :=
  {z | time z.2 < time z.1 ∧ z ∈ H}

theorem measurable_priorBlock {time : X → ℝ} (ht : Measurable time)
    {H : Set (X × X)} (hH : MeasurableSet H) : MeasurableSet (priorBlock time H) :=
  (measurableSet_lt (ht.comp measurable_snd) (ht.comp measurable_fst)).inter hH

/-- Root survival in a two-channel window: the first array contains the exterior
proposals and the second consists of all earlier proposals conflicting with the root. -/
def rootSurvives (time : X → ℝ) (H : Set (X × X)) : Set (Cloud X × Cloud X) :=
  {z | ∃ b, ValidHistory time H (Sum.elim z.1.2 z.2.2) b ∧ ∀ j, b (.inr j) = false}

omit [MeasurableSpace X] in
/-- A root survives exactly when every potential blocker in the blocker channel
is screened by the greedy history in the exterior channel alone. -/
theorem rootSurvives_iff (time : X → ℝ) (H : Set (X × X)) (ext blk : Cloud X) :
    (ext,blk) ∈ rootSurvives time H ↔
      ∀ j, ext ∈ removed time H (Prod.mk (blk.2 j) ⁻¹' priorBlock time H) := by
  classical
  constructor
  · rintro ⟨b,hb,hn⟩
    let c i := b (.inl i)
    have hc : ValidHistory time H ext.2 c := by
      intro i
      constructor
      · intro hi j hj hH
        exact (hb (.inl i)).mp hi (.inl j) hj hH
      · intro hi
        apply (hb (.inl i)).mpr
        intro j
        cases j with
        | inl j => exact hi j
        | inr j => simp [hn]
    intro j
    have neg : ¬ (∀ i, time (Sum.elim ext.2 blk.2 i) < time (blk.2 j) →
        (blk.2 j, Sum.elim ext.2 blk.2 i) ∈ H → b i ≠ true) := by
      intro h
      have h' := (hb (.inr j)).mpr h
      simp [hn] at h'
    push Not at neg
    obtain ⟨i,ht,hH,hi⟩ := neg
    cases i with
    | inl i => exact ⟨c,hc,i,⟨ht,hH⟩,hi⟩
    | inr i => simp [hn] at hi
  · intro h
    obtain ⟨c,hc,hunique⟩ := validHistory_unique time H ext.2
    let b : (Fin ext.1 ⊕ Fin blk.1) → Bool := Sum.elim c (fun _ => false)
    refine ⟨b,?_,fun _ => rfl⟩
    intro i
    cases i with
    | inl i =>
      constructor
      · intro hi j
        cases j with
        | inl j => exact (hc i).mp hi j
        | inr j => simp [b]
      · intro hgood
        exact (hc i).mpr fun j => hgood (.inl j)
    | inr j =>
      obtain ⟨d,hd,i,hi,hdi⟩ := h j
      obtain rfl := hunique d hd
      constructor
      · simp [b]
      · intro hgood
        exact False.elim ((hgood (.inl i) hi.1 hi.2) hdi)


/-- Uniform time on a unit horizon. A physical horizon T is recovered by
multiplying times by T and setting the mean count to T times the spatial intensity. -/
def unitClock : Measure ℝ := volume.restrict (Ioc 0 1)

instance unitClock_probability : IsProbabilityMeasure unitClock :=
  ⟨by simp [unitClock,Real.volume_Ioc]⟩

/-- Lift a spatial contact graph to spacetime. The time coordinate is read by
the greedy recursion, independently of the spatial collision predicate. -/
def spatialContact (K : Set (X × X)) : Set ((X × ℝ) × (X × ℝ)) :=
  (fun z => (z.1.1,z.2.1)) ⁻¹' K

/-- Explicit spacetime one-witness bound. N is the mean number of exterior
proposals in the full horizon, ρ their normalized spatial law, and B the
spatial blockers of the inserted test proposal at unit-clock time s. -/
theorem spacetime_one_witness (N : ℝ≥0) (ρ : Measure X) [IsProbabilityMeasure ρ]
    {K : Set (X × X)} (hK : MeasurableSet K) {B : Set X} (hB : MeasurableSet B)
    {s : ℝ} (hs : s ≤ 1) :
    (N : ℝ) * (∫ q in B, ∫ u in Ioo 0 s, Real.exp (-(N : ℝ)*u*
      ρ.real (B ∪ Prod.mk q ⁻¹' K)) ∂volume ∂ρ) ≤
      (rain N (ρ.prod unitClock)).real
        (removed Prod.snd (spatialContact K) (B ×ˢ Ioo 0 s)) := by
  let μ := ρ.prod unitClock
  let Q := B ×ˢ Ioo (0 : ℝ) s
  let H := spatialContact K
  let D := danger Prod.snd H Q
  have hH : MeasurableSet H := hK.preimage ((measurable_fst.comp measurable_fst).prodMk
    (measurable_fst.comp measurable_snd))
  have hQ : MeasurableSet Q := hB.prod measurableSet_Ioo
  have hD : MeasurableSet D := danger_meas measurable_snd hH hQ
  let d (q : X) := ρ.real (B ∪ Prod.mk q ⁻¹' K)
  let F (z : X × ℝ) := Real.exp (-(N : ℝ)*z.2*d z.1)
  let G (z : X × ℝ) := Real.exp (-(N : ℝ)*μ.real (Prod.mk z ⁻¹' D))
  have hd : Measurable d := (measurable_measure_prodMk_left (hB.preimage measurable_snd |>.union hK)
      (ν := ρ)).ennreal_toReal
  have hF : Measurable F := ((measurable_const.mul measurable_snd).mul (hd.comp measurable_fst)).exp
  have hG : Measurable G := (measurable_const.mul
    (measurable_measure_prodMk_left (ν := μ) hD).ennreal_toReal).exp
  have hFi : IntegrableOn F Q μ := (integrable_const 1).mono' hF.aestronglyMeasurable (by
    filter_upwards [ae_restrict_mem (μ := μ) hQ] with z hz
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr N.coe_nonneg) hz.2.1.le) measureReal_nonneg))
  have hGi : IntegrableOn G Q μ := (integrable_const 1).mono' hG.aestronglyMeasurable (by
    filter_upwards with z
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr N.coe_nonneg)
      measureReal_nonneg))
  have hle (z : X × ℝ) (hz : z ∈ Q) : F z ≤ G z := by
    have sub : Prod.mk z ⁻¹' D ⊆ (B ∪ Prod.mk z.1 ⁻¹' K) ×ˢ Iic z.2 := by
      intro y hy
      exact ⟨hy.2.imp (fun h => h.1) id,hy.1⟩
    have hm := measureReal_mono (μ := μ) sub
    rw [show μ = ρ.prod unitClock by rfl, measureReal_prod_prod,unitClock,
      measureReal_restrict_apply measurableSet_Iic,Iic_inter_Ioc_of_le (hz.2.2.le.trans hs),
      Real.volume_real_Ioc,sub_zero,max_eq_left hz.2.1.le] at hm
    apply Real.exp_le_exp.mpr
    dsimp [d]
    change μ.real (Prod.mk z ⁻¹' D) ≤ ρ.real (B ∪ Prod.mk z.1 ⁻¹' K) * z.2 at hm
    linarith only [mul_le_mul_of_nonneg_left hm N.coe_nonneg]
  have h := (mul_le_mul_of_nonneg_left (setIntegral_mono_on hFi hGi hQ hle) N.coe_nonneg).trans
    (finite_window_one_witness N μ measurable_snd hH hQ)
  have ht : unitClock.restrict (Ioo 0 s) = volume.restrict (Ioo 0 s) := by
    rw [unitClock, Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr]
    exact fun u hu => ⟨hu.1,hu.2.le.trans hs⟩
  rw [setIntegral_prod F hFi] at h
  simpa only [ht] using h


private theorem clocks_meas {time : X → ℝ} (ht : Measurable time) :
    MeasurableSet {a : Cloud X | Function.Injective (time ∘ a.2)} := by
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  change MeasurableSet {x : Fin n → X | ∀ i j, time (x i) = time (x j) → i = j}
  exact (Measurable.forall fun i => Measurable.forall fun j => Measurable.imp
    (measurableSet_eq_fun (ht.comp (measurable_pi_apply i)) (ht.comp (measurable_pi_apply j))).mem
    measurable_const).setOf

/-- Atomless arrival times give an unambiguous strict chronological order almost surely,
even when the spatial mark distribution itself has atoms. -/
theorem rain_distinct_times (M : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ]
    {time : X → ℝ} (ht : Measurable time) (h0 : ∀ u, μ (time ⁻¹' {u}) = 0) :
    ∀ᵐ a ∂rain M μ, Function.Injective (time ∘ a.2) := by
  have hfixed (n : ℕ) : ∀ᵐ x ∂iidArray μ n, Function.Injective (time ∘ x) := by
    cases n with
    | zero => exact ae_of_all _ fun _ i => i.elim0
    | succ n =>
      change ∀ᵐ x ∂iidArray μ (n+1), ∀ i j, time (x i) = time (x j) → i = j
      refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
      by_cases hj : j = i
      · subst j
        exact ae_of_all _ fun _ _ => rfl
      · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
        let T : Set (X × (Fin n → X)) := {z | time z.1 = time (z.2 k)}
        have hT : MeasurableSet T := measurableSet_eq_fun (ht.comp measurable_fst)
          (ht.comp ((measurable_pi_apply k).comp measurable_snd))
        have hnull : (μ.prod (iidArray μ n)) T = 0 := by
          rw [Measure.prod_apply_symm hT]
          have he (y : Fin n → X) : μ ((fun x => (x,y)) ⁻¹' T) = 0 := by
            convert h0 (time (y k)) using 2
            ext; simp [T]
          simp [he]
        have hpre := (measurePreserving_piFinSuccAbove (fun _ => μ) i).measure_preimage
          hT.nullMeasurableSet
        have hne : ∀ᵐ x ∂iidArray μ (n+1), time (x i) ≠ time (x (i.succAbove k)) := by
          rw [ae_iff]
          simp only [not_not]
          convert hpre.trans hnull using 2
          ext; rfl
        exact hne.mono fun _ hn eq => (hn eq).elim
  rw [ae_iff]
  have hm : MeasurableSet {a : Cloud X | ¬ Function.Injective (time ∘ a.2)} := (clocks_meas ht).compl
  rw [rain,Measure.sum_apply _ hm]
  apply ENNReal.tsum_eq_zero.mpr
  intro n
  rw [Measure.smul_apply,Measure.map_apply (measurable_layer n) hm]
  change poissonWeight M n * iidArray μ n {x | ¬ Function.Injective (time ∘ x)} = 0
  rw [ae_iff.mp (hfixed n),mul_zero]

/-- In the spacetime window the clock hypothesis follows from Lebesgue time. -/
theorem spacetime_distinct_times (M : ℝ≥0) (ρ : Measure X) [IsProbabilityMeasure ρ] :
    ∀ᵐ a ∂rain M (ρ.prod unitClock), Function.Injective (Prod.snd ∘ a.2) := by
  apply rain_distinct_times M _ measurable_snd
  intro u
  have e : (Prod.snd ⁻¹' {u} : Set (X × ℝ)) = univ ×ˢ {u} := by ext; simp
  rw [e,Measure.prod_prod,unitClock,measure_singleton, mul_zero]

end SoftShelteringPoissonRain
