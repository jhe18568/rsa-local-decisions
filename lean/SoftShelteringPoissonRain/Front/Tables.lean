import SoftShelteringPoissonRain.Finite

/-! # Finite Poisson proposals and the factorial reference measure

The reference measure lives on arrays. A symmetric test counts each unordered
table once. We also need the exact two-colour formula for *complementary*
subarrays, including the empty ones. -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal NNReal

namespace RsaFormal.ForceFront

variable {X : Type*} [MeasurableSpace X]

/-- Unnormalised reference measure, with the factor `1/n!` on each layer. -/
def tables (μ : Measure X) : Measure (Cloud X) :=
  Measure.sum fun n => ENNReal.ofReal (1 / (n.factorial : ℝ)) •
    (iidArray μ n).map (Sigma.mk n)

theorem tables_integral (μ : Measure X) {f : Cloud X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, f a ∂tables μ = ∑' n, ENNReal.ofReal (1 / (n.factorial : ℝ)) *
      ∫⁻ x, f ⟨n,x⟩ ∂iidArray μ n := by
  simp only [tables, lintegral_sum_measure, lintegral_smul_measure,
    lintegral_map hf (measurable_layer _), smul_eq_mul]

variable [Inhabited X] (μ : Measure X) [IsFiniteMeasure μ]

/-- At zero total intensity the conditional mark law is immaterial. -/
def baseLaw (μ : Measure X) : Measure X :=
  if μ univ = 0 then Measure.dirac default else (μ univ)⁻¹ • μ

instance : IsProbabilityMeasure (baseLaw μ) where
  measure_univ := by
    unfold baseLaw
    split
    · simp
    · rename_i h
      simp [ENNReal.inv_mul_cancel h (measure_ne_top μ univ)]

def rate (μ : Measure X) : ℝ≥0 := (μ univ).toNNReal

theorem rate_smul : (rate μ : ℝ≥0∞) • baseLaw μ = μ := by
  rw [rate, ENNReal.coe_toNNReal (measure_ne_top μ univ), baseLaw]
  split
  · rename_i h
    ext s
    simp [h, (measure_mono (subset_univ s)).trans_eq h |>.antisymm bot_le]
  · rename_i h
    rw [smul_smul, ENNReal.mul_inv_cancel h (measure_ne_top μ univ), one_smul]

/-- The input rain has a Poisson count and conditionally iid marks. -/
def process (μ : Measure X) : Measure (Cloud X) := rain (rate μ) (baseLaw μ)

instance : IsProbabilityMeasure (process μ) := rainProbability _ _

private theorem array_scale (n : ℕ) :
    iidArray μ n = (rate μ : ℝ≥0∞)^n • iidArray (baseLaw μ) n := by
  apply Measure.pi_eq
  intro s _
  rw [Measure.smul_apply, smul_eq_mul, iidArray, Measure.pi_pi]
  have he (i : Fin n) : μ (s i) = rate μ * baseLaw μ (s i) := by
    exact (congrArg (fun ν : Measure X => ν (s i)) (rate_smul μ)).symm
  simp only [he, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

theorem tables_eq : tables μ = ENNReal.ofReal (Real.exp (μ.real univ)) • process μ := by
  ext s hs
  rw [tables, Measure.sum_apply _ hs, Measure.smul_apply, process, rain,
    Measure.sum_apply _ hs, smul_eq_mul, ← ENNReal.tsum_mul_left]
  congr 1
  funext n
  rw [Measure.smul_apply, Measure.smul_apply, array_scale,
    Measure.map_apply (measurable_layer n) hs, Measure.smul_apply,
    Measure.map_apply (measurable_layer n) hs]
  simp only [smul_eq_mul, ← mul_assoc]
  congr 1
  change _ = ENNReal.ofReal (Real.exp (rate μ)) * poissonWeight (rate μ) n
  rw [poissonWeight, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (rate μ).coe_nonneg,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← mul_div_assoc, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  ring

instance : IsFiniteMeasure (tables μ) where
  measure_univ_lt_top := by
    rw [tables_eq, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top

theorem process_eq : process μ = ENNReal.ofReal (Real.exp (-μ.real univ)) • tables μ := by
  rw [tables_eq, smul_smul, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_smul]

theorem process_void {D : Set X} (hD : MeasurableSet D) :
    process μ (voidEvent D) = ENNReal.ofReal (Real.exp (-μ.real D)) := by
  have h : μ.real D = rate μ * (baseLaw μ).real D := by
    have he := congrArg (fun ν : Measure X => ν D) (rate_smul μ)
    simp only [Measure.smul_apply, smul_eq_mul] at he
    rw [Measure.real, ← he, ENNReal.toReal_mul, ENNReal.coe_toReal]
    rfl
  rw [process, rain_void _ _ hD, h, neg_mul]

theorem tables_void {D : Set X} (hD : MeasurableSet D) :
    tables μ (voidEvent D) = ENNReal.ofReal (Real.exp (μ.real univ - μ.real D)) := by
  rw [tables_eq, Measure.smul_apply, smul_eq_mul, process_void μ hD,
    ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, sub_eq_add_neg]

theorem tables_distinct {t : X → ℝ} (ht : Measurable t) (h0 : ∀ u, μ (t ⁻¹' {u}) = 0) :
    ∀ᵐ a ∂tables μ, Function.Injective (t ∘ a.2) := by
  by_cases h : μ univ = 0
  · have hv : tables μ (voidEvent univ)ᶜ = 0 := by
      rw [measure_compl (void_meas MeasurableSet.univ) (measure_ne_top _ _),
        tables_void μ MeasurableSet.univ, sub_self, tables_eq, Measure.smul_apply,
        smul_eq_mul, measure_univ, Measure.real, h]
      simp
    filter_upwards [show ∀ᵐ a ∂tables μ, a ∈ voidEvent univ from ae_iff.mpr hv] with a ha
    exact fun i => (ha i trivial).elim
  rw [tables_eq]
  apply Measure.ae_smul_measure
  apply rain_distinct_times _ _ ht
  intro u
  simp [baseLaw, h, h0 u]

/-- Mecke with the actual (not normalised) mark intensity. -/
theorem process_mecke {f : X × Cloud X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ a, deletionSum (fun n z => f (z.1,⟨n,z.2⟩)) a ∂process μ) =
      ∫⁻ q, ∫⁻ a, f (q,a) ∂process μ ∂μ := by
  rw [process, mecke_one _ _ (fun n z => f (z.1,⟨n,z.2⟩)) (fun n =>
    hf.comp (measurable_fst.prodMk ((measurable_layer n).comp measurable_snd)))]
  exact (lintegral_smul_measure (rate μ : ℝ≥0∞)
    (fun q => ∫⁻ a, f (q,a) ∂process μ)).symm.trans
      (by rw [rate_smul]; rfl)

theorem tables_mecke {f : X × Cloud X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ a, deletionSum (fun n z => f (z.1,⟨n,z.2⟩)) a ∂tables μ) =
      ∫⁻ q, ∫⁻ a, f (q,a) ∂tables μ ∂μ := by
  simp only [tables_eq, lintegral_smul_measure, smul_eq_mul, process_mecke μ hf,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

section Split

variable {n : ℕ}

/-- Extract a subarray in the original enumeration order. -/
def subrow (s : Finset (Fin n)) (x : Fin n → X) : Cloud X :=
  ⟨s.card, fun i => x (s.orderEmbOfFin rfl i)⟩

omit [Inhabited X] in
theorem measurable_subrow (s : Finset (Fin n)) : Measurable (subrow (X := X) s) :=
  (measurable_layer _).comp (Measurable.of_eval fun _ => measurable_pi_apply _)

theorem row_mem (s : Finset (Fin n)) (i : Fin s.card) : s.orderEmbOfFin rfl i ∈ s :=
  (s.orderIsoOfFin rfl i).property

theorem row_surj {s : Finset (Fin n)} {i : Fin n} (hi : i ∈ s) :
    ∃ j, s.orderEmbOfFin rfl j = i := by
  have : i ∈ range (s.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hi
  exact this

omit [MeasurableSpace X] [Inhabited X] in
theorem subrow_all (s : Finset (Fin n)) (x : Fin n → X) (P : X → Prop) :
    (∀ i, P ((subrow s x).2 i)) ↔ ∀ j ∈ s, P (x j) := by
  constructor
  · intro h j hj
    obtain ⟨i,rfl⟩ := row_surj hj
    exact h i
  · exact fun h i => h _ (row_mem s i)

omit [MeasurableSpace X] [Inhabited X] in
theorem subrow_prod {M : Type*} [CommMonoid M] (s : Finset (Fin n)) (x : Fin n → X)
    (g : X → M) : (∏ i, g ((subrow s x).2 i)) = ∏ j ∈ s, g (x j) := by
  rw [Finset.prod_subtype s (p := fun i => i ∈ s) (fun _ => Iff.rfl)]
  exact Fintype.prod_equiv (s.orderIsoOfFin rfl).toEquiv _ _ fun _ => rfl

private def positions (s : Finset (Fin n)) : Fin s.card ⊕ Fin sᶜ.card ≃ Fin n :=
  (Equiv.sumCongr (s.orderIsoOfFin rfl).toEquiv
    ((sᶜ.orderIsoOfFin rfl).toEquiv.trans (Equiv.subtypeEquivRight
      (fun _ => Finset.mem_compl)))).trans (Equiv.sumCompl (· ∈ s))

omit [Inhabited X] in
private theorem row_preserving (s : Finset (Fin n)) :
    MeasurePreserving (fun x : Fin n → X => ((subrow s x).2,(subrow sᶜ x).2))
      (iidArray μ n) ((iidArray μ s.card).prod (iidArray μ sᶜ.card)) := by
  let e := positions s
  have h := (measurePreserving_sumPiEquivProdPi (fun _ : Fin s.card ⊕ Fin sᶜ.card => μ)).comp
    (measurePreserving_piCongrLeft (fun _ => μ) e.symm)
  have he (x : Fin n → X) :
      MeasurableEquiv.piCongrLeft (fun _ => X) e.symm x = fun j => x (e j) := by
    funext j
    simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
      eq_rec_constant, Equiv.symm_symm]
  simp only [Function.comp_def, he] at h
  exact h

private theorem diagonal (f : ℕ → ℕ → ℝ≥0∞) :
    ∑' n, ∑ k ∈ Finset.range (n+1), f k (n-k) = ∑' k, ∑' l, f k l := by
  rw [← ENNReal.tsum_prod, ← ENNReal.tsum_fiberwise _ (fun z : ℕ × ℕ => z.1 + z.2)]
  congr 1
  funext n
  have e : (fun z : ℕ × ℕ => z.1 + z.2) ⁻¹' {n} =
      (↑(Finset.antidiagonal n) : Set (ℕ × ℕ)) := by ext; simp
  rw [e, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ f n]
  exact ((Finset.antidiagonal n).tsum_subtype (fun z => f z.1 z.2)).symm

private theorem factorial_cancel {k n : ℕ} (h : k ≤ n) :
    ENNReal.ofReal (1 / (n.factorial : ℝ)) * n.choose k =
      ENNReal.ofReal (1 / (k.factorial : ℝ)) * ENNReal.ofReal (1 / ((n-k).factorial : ℝ)) := by
  have hf := Nat.add_choose_mul_factorial_mul_factorial (n-k) k
  rw [Nat.sub_add_cancel h] at hf
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  exact_mod_cast (by simpa [mul_comm, mul_assoc, mul_left_comm] using hf :
    n.choose k * k.factorial * (n-k).factorial = n.factorial)

/-- All ways of assigning two colours to a single array integrate to two
independent reference tables. The rows are complementary, not independent
conditional on the original proposals. -/
theorem tables_split {f : Cloud X × Cloud X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ a, ∑ s : Finset (Fin a.1), f (subrow s a.2, subrow sᶜ a.2) ∂tables μ) =
      ∫⁻ a, ∫⁻ b, f (a,b) ∂tables μ ∂tables μ := by
  let I (k l : ℕ) := ∫⁻ x, ∫⁻ y, f (⟨k,x⟩,⟨l,y⟩) ∂iidArray μ l ∂iidArray μ k
  let w (k : ℕ) := ENNReal.ofReal (1 / (k.factorial : ℝ))
  have hm (n : ℕ) (s : Finset (Fin n)) :
      Measurable (fun x => f (subrow s x,subrow sᶜ x)) :=
    hf.comp ((measurable_subrow s).prodMk (measurable_subrow sᶜ))
  have he (n : ℕ) (s : Finset (Fin n)) :
      (∫⁻ x, f (subrow s x,subrow sᶜ x) ∂iidArray μ n) = I s.card (n - s.card) := by
    have h := hf.comp ((measurable_layer s.card).prodMap (measurable_layer sᶜ.card))
    have h' := ((row_preserving μ s).lintegral_comp h).trans (lintegral_prod _ h.aemeasurable)
    change (∫⁻ x, f (subrow s x,subrow sᶜ x) ∂iidArray μ n) = I s.card sᶜ.card at h'
    simpa only [Finset.card_compl, Fintype.card_fin] using h'
  have hsum : Measurable (fun a : Cloud X =>
      ∑ s : Finset (Fin a.1), f (subrow s a.2,subrow sᶜ a.2)) :=
    measurable_on_layers fun n => Finset.measurable_fun_sum (f := fun s x =>
      f (subrow s x,subrow sᶜ x)) Finset.univ (fun s _ => hm n s)
  have rhs (a : Cloud X) := tables_integral μ (hf.comp (measurable_prodMk_left (x := a)))
  rw [tables_integral μ hsum, tables_integral μ hf.lintegral_prod_right']
  trans ∑' n, ∑ k ∈ Finset.range (n+1), w k * (w (n-k) * I k (n-k))
  · congr 1
    funext n
    rw [lintegral_finsetSum (f := fun (s : Finset (Fin n)) x => f (subrow s x,subrow sᶜ x))
      Finset.univ (fun s _ => hm n s)]
    simp_rw [he]
    rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card (fun k => I k (n-k)),
      Finset.card_fin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [nsmul_eq_mul, ← mul_assoc, factorial_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hk)),
      mul_assoc]
  · rw [diagonal (fun k l => w k * (w l * I k l))]
    congr 1
    funext k
    simp only [Function.comp_def] at rhs
    simp_rw [rhs]
    have hmeas (l : ℕ) := hf.comp ((measurable_layer k).prodMap (measurable_layer l))
    rw [lintegral_tsum (f := fun l x => w l * ∫⁻ y, f (⟨k,x⟩,⟨l,y⟩) ∂iidArray μ l)
      (fun l => (measurable_const.mul (hmeas l).lintegral_prod_right').aemeasurable),
      ← ENNReal.tsum_mul_left]
    congr 1
    funext l
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end Split
end RsaFormal.ForceFront
