import SoftShelteringPoissonRain.Local.Earliest

/-! # Exact Volterra equation in the starting time -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Local
open Window

variable {S : Scene}

open scoped Topology
variable {h t u : ℝ} (c : Clock S.T h) {f : Test} {C : ℝ}

def gainAt (Y : State) (f : Test) (s : ℝ) (p : Pose) :=
  Real.exp (-c.slot s * degree S Y p) * future S c.slot f s (insert p Y)

def birth (Y : State) (f : Test) (s : ℝ) := ∫ p in free S Y, gainAt c Y f s p ∂S.window.μ

theorem term_nn (S : Scene) (σ) (hf : ∀ Y, 0 ≤ f Y) (t Y a) : 0 ≤ term S σ f t Y a := by
  unfold term
  split
  · exact mul_nonneg (Real.exp_pos _).le (hf _)
  · exact le_rfl

theorem future_nn (S : Scene) (σ) (hf : ∀ Y, 0 ≤ f Y) (t Y) : 0 ≤ future S σ f t Y :=
  integral_nonneg (term_nn S σ hf t Y)

theorem gainAt_meas (Y : State) (hf : Reads f) :
    Measurable fun z : ℝ × Pose => gainAt c Y f z.1 z.2 :=
  (((c.meas.comp measurable_fst).neg.mul
    ((degree_meas S Y).comp measurable_snd)).exp.mul (future_param S c.meas hf Y))

theorem birth_meas (Y : State) (hf : Reads f) : Measurable (birth c Y f) :=
  (gainAt_meas c Y hf).stronglyMeasurable.integral_prod_right'.measurable

theorem gainAt_nn (Y : State) (hn : ∀ Y, 0 ≤ f Y) (s p) : 0 ≤ gainAt c Y f s p :=
  mul_nonneg (Real.exp_pos _).le (future_nn S _ hn _ _)

theorem birth_nn (Y : State) (hn : ∀ Y, 0 ≤ f Y) (s) : 0 ≤ birth c Y f s :=
  integral_nonneg (gainAt_nn c Y hn s)

theorem gainAt_bound (Y : State) (hb : Bdd f C) {s : ℝ} (hs : s ∈ Ioo 0 S.T) (p) :
    |gainAt c Y f s p| ≤ C * tableSize S := by
  rw [gainAt,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (c.mem s hs).1) (degree_nn S Y p)))).trans
      (future_bound S _ hb _ _)

theorem birth_bound (Y : State) (hb : Bdd f C) {s : ℝ} (hs : s ∈ Ioo 0 S.T) :
    |birth c Y f s| ≤ C * tableSize S * total S :=
  (int_set_bound (free_meas S Y) (fun p _ => gainAt_bound c Y hb hs p)).trans
    (mul_le_mul_of_nonneg_left (vol_bounds S Y).2 (mul_nonneg hb.nonneg measureReal_nonneg))

theorem birth_int (Y : State) (hf : Regular f) (ht : 0 ≤ t) (hu : u ≤ S.T) :
    IntegrableOn (birth c Y f) (Ioc t u) := by
  rw [MeasureTheory.IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  obtain ⟨C,hb⟩ := hf.2
  exact (integrable_const (C * tableSize S * total S)).mono'
    (birth_meas c Y hf.1).aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioo).mono
      fun s hs => (Real.norm_eq_abs _).trans_le
        (birth_bound c Y hb ⟨ht.trans_lt hs.1,hs.2.trans_le hu⟩))

theorem future_ofReal (hf : Regular f) (hn : ∀ Y, 0 ≤ f Y) (s Y) :
    ENNReal.ofReal (future S c.slot f s Y) =
      ∫⁻ a, ENNReal.ofReal (term S c.slot f s Y a) ∂tables S.window.spacetime :=
  ofReal_integral_eq_lintegral_ofReal (term_int S c.meas hf s Y)
    (Filter.Eventually.of_forall (term_nn S _ hn s Y))

private theorem entry_average (hf : Regular f) (hn : ∀ Y, 0 ≤ f Y) (Y : State) (t u : ℝ)
    (q : Drop Pose) :
    (∫⁻ a, entry S c.slot f Y t u (q,a) ∂tables S.window.spacetime) =
      if q.2 ∈ Ioc t u then
        (free S Y).indicator (fun p => ENNReal.ofReal (gainAt c Y f q.2 p)) q.1 else 0 := by
  by_cases hp : q.1 ∈ free S Y <;> by_cases hs : q.2 ∈ Ioc t u <;>
    simp [hp,hs,entry,gainAt, ENNReal.ofReal_mul (Real.exp_pos _).le,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,future_ofReal c hf hn]

theorem entry_integral (hf : Regular f) (hn : ∀ Y, 0 ≤ f Y) (Y : State)
    (ht : 0 ≤ t) (hu : u ≤ S.T) :
    (∫⁻ q, ∫⁻ a, entry S c.slot f Y t u (q,a) ∂tables S.window.spacetime ∂S.window.spacetime) =
      ENNReal.ofReal (∫ s in Ioc t u, birth c Y f s) := by
  have hm := (entry_meas c.meas hf.1 S Y t u).lintegral_prod_right' (ν := tables S.window.spacetime)
  refine (lintegral_prod_symm (μ := S.window.μ) (ν := S.window.time) _ hm.aemeasurable).trans ?_
  simp_rw [entry_average c hf hn]
  let G (s : ℝ) := ∫⁻ p in free S Y, ENNReal.ofReal (gainAt c Y f s p) ∂S.window.μ
  have he (s : ℝ) : (∫⁻ p, if s ∈ Ioc t u then (free S Y).indicator
      (fun p => ENNReal.ofReal (gainAt c Y f s p)) p else 0 ∂S.window.μ) =
      (Ioc t u).indicator G s := by
    by_cases hs : s ∈ Ioc t u
    · simp only [hs,↓reduceIte,indicator_of_mem hs,G,lintegral_indicator (free_meas S Y)]
    · simp [hs]
  simp_rw [he]
  have hw : S.window.time.restrict (Ioc t u) = volume.restrict (Ioc t u) := by
    rw [time,Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      Measure.restrict_restrict_of_subset (Ioc_subset_Ioc ht (show u ≤ S.window.T from hu))]
  rw [lintegral_indicator measurableSet_Ioc, hw,
    ofReal_integral_eq_lintegral_ofReal (birth_int c Y hf ht hu)
      (Filter.Eventually.of_forall (birth_nn c Y hn))]
  apply lintegral_congr_ae
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hi : IntegrableOn (gainAt c Y f s) (free S Y) S.window.μ :=
    int_abs ((gainAt_meas c Y hf.1).comp (measurable_prodMk_left (x := s)))
      (gainAt_bound c Y hf.2.choose_spec ⟨ht.trans_lt hs.1,hs.2.trans_le hu⟩)
  exact (ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (gainAt_nn c Y hn s))).symm

theorem future_split (hf : Regular f) (hn : ∀ Y, 0 ≤ f Y) (Y : State)
    (ht : 0 ≤ t) (htu : t ≤ u) (hu : u ≤ S.T) :
    future S c.slot f t Y = future S c.slot f u Y + ∫ s in Ioc t u, birth c Y f s := by
  have hh : (fun a => ENNReal.ofReal (term S c.slot f t Y a)) =ᵐ[tables S.window.spacetime]
      fun a => ENNReal.ofReal (term S c.slot f u Y a) +
        deletionSum (fun n z => entry S c.slot f Y t u (z.1,⟨n,z.2⟩)) a := by
    filter_upwards [S.tables_support, tables_distinct S.window.spacetime measurable_snd
      S.window.no_time_atoms] with a ha hd
    exact first_partition c f Y htu a (fun i => (ha i).2) hd
  have hpos := integral_nonneg (f := birth c Y f) (μ := volume.restrict (Ioc t u)) (birth_nn c Y hn)
  apply (ENNReal.ofReal_eq_ofReal_iff (future_nn S _ hn _ _)
    (add_nonneg (future_nn S _ hn _ _) hpos)).mp
  rw [ENNReal.ofReal_add (future_nn S _ hn _ _) hpos,future_ofReal c hf hn,
    future_ofReal c hf hn,lintegral_congr_ae hh,
    lintegral_add_left (term_meas S c.meas hf.1 u Y).ennreal_ofReal,
    tables_mecke _ (entry_meas c.meas hf.1 S Y t u), entry_integral c hf hn Y ht hu]

theorem future_primitive (hf : Regular f) (hn : ∀ Y, 0 ≤ f Y) (Y : State)
    (ht : t ∈ Icc 0 S.T) :
    future S c.slot f t Y =
      future S c.slot f 0 Y - ∫ s in (0:ℝ)..t, birth c Y f s := by
  rw [intervalIntegral.integral_of_le ht.1,future_split c hf hn Y le_rfl ht.1 ht.2]
  ring

theorem future_cont (hf : Regular f) (hn : ∀ Y, 0 ≤ f Y) (Y : State) :
    ContinuousOn (fun t => future S c.slot f t Y) (Icc 0 S.T) := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le S.pos.le).mpr
    (birth_int c Y hf le_rfl le_rfl)
  have hc := intervalIntegral.continuousOn_primitive_interval' hi (left_mem_uIcc)
  rw [uIcc_of_le S.pos.le] at hc
  exact (continuousOn_const.sub hc).congr (fun _ ht => future_primitive c hf hn Y ht)

theorem birth_cont (hf : Regular f) (hn : ∀ Y, 0 ≤ f Y) (Y : State)
    (ht : t ∈ Ioo 0 S.T) (hs : ContinuousAt c.slot t) : ContinuousAt (birth c Y f) t := by
  obtain ⟨C,hb⟩ := hf.2
  refine continuousAt_of_dominated (F := gainAt c Y f)
    (Filter.Eventually.of_forall fun s =>
      ((gainAt_meas c Y hf.1).comp (measurable_prodMk_left (x := s))).aestronglyMeasurable)
    ?_ (integrable_const (C * tableSize S)) ?_
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs'
    exact Filter.Eventually.of_forall fun p =>
      (Real.norm_eq_abs _).trans_le (gainAt_bound c Y hb hs' p)
  · filter_upwards with p
    exact (hs.neg.mul continuousAt_const).rexp.mul
      ((future_cont c hf hn (insert p Y)).continuousAt (Icc_mem_nhds ht.1 ht.2))

/-- Differentiation is only at interior points of continuity of the clock. -/
theorem future_deriv (hf : Regular f) (hn : ∀ Y, 0 ≤ f Y) (Y : State)
    (ht : t ∈ Ioo 0 S.T) (hs : ContinuousAt c.slot t) :
    HasDerivAt (fun t => future S c.slot f t Y) (-birth c Y f t) t := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mpr
    (birth_int c Y hf le_rfl ht.2.le)
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    (birth_meas c Y hf.1).stronglyMeasurable.stronglyMeasurableAtFilter (birth_cont c hf hn Y ht hs)
  apply (hd.const_sub (future S c.slot f 0 Y)).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs'
  exact future_primitive c hf hn Y hs'

end RsaFormal.ForceFront.Local
