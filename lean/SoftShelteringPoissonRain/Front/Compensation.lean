import SoftShelteringPoissonRain.Front.Retained

/-! # The first-seal readout really is an acceptance intensity

Delete a proposed label from the *input* rain. All decisions before its
time are unchanged. Reduced Mecke therefore counts the accepted labels by
integrating the times at which a fresh label could be accepted. -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical

namespace RsaFormal.ForceFront
open Window

variable {P : Type*} [MeasurableSpace P] {n : ℕ}

/-- Absolutely no decision strictly before i can depend on i. -/
theorem past_delete_on (C : Collision P) (D : Set (Drop P)) (v : Fin (n+1) → Drop P) (i : Fin (n+1))
    (j : Fin n) (ht : (v (i.succAbove j)).2 < (v i).2) :
    i.succAbove j ∈ winners C D v ↔ j ∈ winners C D (rest v i).2 := by
  change i.succAbove j ∈ winners C D v ↔ j ∈ winners C D (fun k => v (i.succAbove k))
  induction j using (finite_time_order Prod.snd (fun k => v (i.succAbove k))).induction with
  | h j ih =>
    rw [wins C D v, wins C D (fun k => v (i.succAbove k)) j]
    refine and_congr_right fun _ => ⟨fun h k hk lt => ?_,fun h k hk lt => ?_⟩
    · exact h _ ((ih k lt (lt.trans ht)).mpr hk) lt
    · have ne : k ≠ i := fun e => (lt.trans ht).ne (congrArg (fun m => (v m).2) e)
      obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq ne
      exact h l ((ih l lt (lt.trans ht)).mp hk) lt

theorem past_delete (C : Collision P) (v : Fin (n+1) → Drop P) (i : Fin (n+1))
    (j : Fin n) (ht : (v (i.succAbove j)).2 < (v i).2) :
    i.succAbove j ∈ winners C univ v ↔ j ∈ winners C univ (rest v i).2 :=
  past_delete_on C univ v i j ht

theorem accepted_iff_free_on (C : Collision P) (D : Set (Drop P)) (v : Fin (n+1) → Drop P) (i : Fin (n+1)) :
    i ∈ winners C D v ↔ v i ∈ hole C D (accepted C D (rest v i)) := by
  rw [wins C D v i, hole, mem_ofPred_eq,accepted,
    subrow_all _ (rest v i).2 (fun q => C.hit (v i).1 q.1 → (v i).2 ≤ q.2)]
  refine and_congr_right fun _ => ⟨fun h j hj hit => le_of_not_gt fun lt => ?_,
    fun h j hj lt hit => ?_⟩
  · exact h _ ((past_delete_on C D v i j lt).mpr hj) lt hit
  · have ne : j ≠ i := fun e => lt.ne (congrArg (fun m => (v m).2) e)
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq ne
    exact lt.not_ge (h k ((past_delete_on C D v i k lt).mp hj) hit)

theorem accepted_iff_free (C : Collision P) (v : Fin (n+1) → Drop P) (i : Fin (n+1)) :
    i ∈ winners C univ v ↔ v i ∈ hole C univ (accepted C univ (rest v i)) :=
  accepted_iff_free_on C univ v i

/-- Number of labels whose pose belongs to B, with multiplicities. -/
def countIn (B : Set P) (a : Record P) : ℕ :=
  (Finset.univ.filter fun i => (a.2 i).1 ∈ B).card

theorem countIn_meas {B : Set P} (hB : MeasurableSet B) : Measurable (countIn B) := by
  apply measurable_on_layers
  intro k
  simp only [countIn,Finset.card_filter]
  exact Finset.measurable_fun_sum (f := fun (i : Fin k) (v : Fin k → Drop P) =>
    if (v i).1 ∈ B then 1 else (0 : ℕ)) Finset.univ fun i _ =>
      Measurable.ite (hB.preimage (measurable_pi_apply i).fst) measurable_const measurable_const

omit [MeasurableSpace P] in
theorem count_subrow (B : Set P) (v : Fin n → Drop P) (s : Finset (Fin n)) :
    (countIn B (subrow s v) : ℝ≥0∞) =
      ∑ i, if i ∈ s ∧ (v i).1 ∈ B then 1 else (0 : ℝ≥0∞) := by
  rw [countIn,← Finset.sum_boole]
  trans ∑ i ∈ s, if (v i).1 ∈ B then 1 else (0 : ℝ≥0∞)
  · rw [Finset.sum_subtype s (p := fun i => i ∈ s) (fun _ => Iff.rfl)]
    exact Fintype.sum_equiv (s.orderIsoOfFin rfl).toEquiv _ _ fun _ => rfl
  · conv_lhs => rw [← Finset.univ_inter s, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp_all

variable (C : Collision P) (B : Set P)

def freshSet : Set (Drop P × Record P) :=
  {z | z.1 ∈ hole C univ (accepted C univ z.2) ∧ z.1.1 ∈ B}

theorem fresh_meas (hB : MeasurableSet B) : MeasurableSet (freshSet C B) :=
  ((hole_meas C _ MeasurableSet.univ).preimage
    (measurable_fst.prodMk ((measurable_accepted C _ MeasurableSet.univ).comp measurable_snd))).inter
    (hB.preimage measurable_fst.fst)

theorem count_delete (a : Record P) :
    (countIn B (accepted C univ a) : ℝ≥0∞) =
      deletionSum (fun n z => (freshSet C B).indicator 1 (z.1,⟨n,z.2⟩)) a := by
  obtain ⟨n,v⟩ := a
  rw [accepted,count_subrow]
  cases n with
  | zero => simp [deletionSum]
  | succ n =>
    rw [deletionSum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [accepted_iff_free,indicator, freshSet,mem_ofPred_eq,Pi.one_apply,rest]
    split
    · rename_i h; exact (ite_eq_left h).symm
    · rename_i h; exact (ite_eq_right h).symm

namespace Window
variable (W : Window P)

theorem fresh_volume (hB : MeasurableSet B) (a : Record P) :
    W.spacetime ((fun q => (q,a)) ⁻¹' freshSet W.C B) =
      ∫⁻ p in B, ENNReal.ofReal (W.full.block (accepted W.C univ a) p) ∂W.μ := by
  rw [spacetime, Measure.prod_apply ((fresh_meas _ _ hB).preimage measurable_prodMk_right),
    ← lintegral_indicator hB]
  apply lintegral_congr
  intro p
  by_cases hp : p ∈ B
  · rw [indicator_of_mem hp]
    have he := hole_fiber (W.left p + 1) W.full (accepted W.C univ a) p
    rw [ite_eq_left (lt_add_one _)] at he
    refine Eq.trans ?_ he
    rw [time, Measure.restrict_apply' measurableSet_Ioo,Measure.restrict_apply' measurableSet_Ioo]
    congr 1
    ext t
    simp [freshSet,hole,active,full,hp,and_assoc,and_comm,and_left_comm]
  · simp [freshSet,preimage,hp,indicator]

/-- Mecke compensation on a finite window, without a stationarity assumption. -/
theorem count_compensation [Inhabited P] (hB : MeasurableSet B) :
    (∫⁻ a, (countIn B (accepted W.C univ a) : ℝ≥0∞) ∂process W.spacetime) =
      ∫⁻ p in B, ∫⁻ a, ENNReal.ofReal (W.full.block (accepted W.C univ a) p)
        ∂process W.spacetime ∂W.μ := by
  have hm : Measurable ((freshSet W.C B).indicator (1 : Drop P × Record P → ℝ≥0∞)) :=
    measurable_one.indicator (fresh_meas _ _ hB)
  simp_rw [count_delete]
  rw [process_mecke _ hm, lintegral_lintegral_swap
    (f := fun q a => (freshSet W.C B).indicator 1 (q,a)) hm.aemeasurable]
  have he (a : Record P) : (∫⁻ q, (freshSet W.C B).indicator 1 (q,a) ∂W.spacetime) =
      ∫⁻ p in B, ENNReal.ofReal (W.full.block (accepted W.C univ a) p) ∂W.μ := by
    rw [← W.fresh_volume B hB a, ← lintegral_indicator_one
      ((fresh_meas W.C B hB).preimage (measurable_prodMk_right (y := a)))]
    rfl
  simp_rw [he]
  exact lintegral_lintegral_swap
    (f := fun a p => ENNReal.ofReal (W.full.block (accepted W.C univ a) p))
    (((block_param W.full).comp (((measurable_accepted W.C _ MeasurableSet.univ).comp
      measurable_fst).prodMk measurable_snd)).ennreal_ofReal.aemeasurable)

end Window
namespace Scene
variable (S : Scene)

/-- The physical mean free lifetime of a probe under full, uncut RSA. -/
def intensity (p : Pose) :=
  ∫ a, S.window.full.block (S.rsa a) p ∂process S.window.spacetime

theorem clock_meas : Measurable (fun z : Record Pose × Pose =>
    S.window.full.block (S.rsa z.1) z.2) :=
  Query.block_meas (b := fun _ => S.window.full) (S.window.full.meas.comp measurable_snd)
    (a := S.rsa) S.rsa_meas

theorem intensity_meas : Measurable S.intensity :=
  S.clock_meas.stronglyMeasurable.integral_prod_left'.measurable

theorem intensity_bounds (p : Pose) : S.intensity p ∈ Icc 0 S.T := by
  have hn (a) := ((S.window.full.block (S.rsa a)).bounds p).1
  have h : 0 ≤ S.intensity p := integral_nonneg hn
  refine ⟨h,?_⟩
  rw [← Real.norm_of_nonneg h]
  have hu : (process S.window.spacetime).real univ = 1 := probReal_univ
  conv_rhs => rw [← mul_one S.T, ← hu]
  exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun a =>
    (Real.norm_of_nonneg (hn a)).trans_le ((S.window.full.block (S.rsa a)).bounds p).2)

theorem intensity_ofReal (p : Pose) : ENNReal.ofReal (S.intensity p) =
    ∫⁻ a, ENNReal.ofReal (S.window.full.block (S.rsa a) p) ∂process S.window.spacetime := by
  have h (a) := (S.window.full.block (S.rsa a)).bounds p
  exact ofReal_integral_eq_lintegral_ofReal
    ((integrable_const S.T).mono'
      (S.clock_meas.comp (measurable_prodMk_right (y := p))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun a => (Real.norm_of_nonneg (h a).1).trans_le (h a).2))
    (Filter.Eventually.of_forall fun a => (h a).1)

/-- The integral of w over *every* Borel B is the expected number of
actual acceptances in B, including when more than one can be accepted. -/
theorem expected_count {B : Set Pose} (hB : MeasurableSet B) :
    (∫ a, (countIn B (S.rsa a) : ℝ) ∂process S.window.spacetime) =
      ∫ p in B, S.intensity p ∂S.window.μ := by
  have hm : Measurable (fun a => (countIn B (S.rsa a) : ℝ≥0∞)) :=
    (measurable_of_countable (f := fun n : ℕ => (n : ℝ≥0∞))).comp
      ((countIn_meas hB).comp S.rsa_meas)
  have he := integral_toReal (μ := process S.window.spacetime) hm.aemeasurable
    (Filter.Eventually.of_forall fun a => ENNReal.natCast_lt_top _)
  simp only [ENNReal.toReal_natCast] at he
  rw [he]
  unfold rsa
  rw [count_compensation B S.window hB,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun p =>
      (S.intensity_bounds p).1) S.intensity_meas.aestronglyMeasurable]
  simp_rw [S.intensity_ofReal]
  rfl

theorem right_intensity (x : ℝ) {p : Pose} (hp : x ≤ S.window.left p) :
    S.intensity p = ∫ a, S.window.full.block (S.kept x a) p ∂process S.window.spacetime := by
  unfold kept intensity
  simp_rw [block_retain _ x _ hp]

theorem right_readout (x : ℝ) {p : Pose} (hp : x ≤ S.window.left p) :
    ENNReal.ofReal (S.intensity p) =
      ∫⁻ z, ENNReal.ofReal (S.window.full.block z p) * S.retainedWeight x z
        ∂tables S.window.spacetime := by
  rw [S.intensity_ofReal]
  have hm := ((block_param S.window.full).comp
    (measurable_prodMk_right (y := p))).ennreal_ofReal
  rw [← S.retained_law x (F := fun a => ENNReal.ofReal (S.window.full.block a p)) hm]
  unfold kept
  simp_rw [block_retain _ x _ hp]

end Scene
end RsaFormal.ForceFront
