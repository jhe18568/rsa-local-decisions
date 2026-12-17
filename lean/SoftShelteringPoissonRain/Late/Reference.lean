import SoftShelteringPoissonRain.Late.Balance

/-! # Reference measures for a partially completed clock vector -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Late
open Window Midpoint

/-- The dominating clock measure on the actual finite time interval. -/
def clock (v u : ℝ) := (volume.restrict (Ioo 0 u)).withDensity (fun t => ENNReal.ofReal (γ v t))

variable {v t u : ℝ}

instance (v u : ℝ) : IsFiniteMeasure (clock v u) := by
  constructor
  have hi := (gamma_cont v).continuousOn.integrableOn_Icc (μ := volume) (a := 0) (b := u)
  rw [clock,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact Integrable.lintegral_lt_top (hi.mono_set Ioo_subset_Icc_self)

theorem clock_mass (hv : 0 ≤ v) (hu : 0 ≤ u) : clock v u univ = ENNReal.ofReal (H v u) := by
  rw [clock,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,H_eq v hu,
    ofReal_integral_eq_lintegral_ofReal
      ((gamma_cont v).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (Filter.Eventually.of_forall (gamma_nn hv))]

theorem clock_cut (v : ℝ) (h : t ≤ u) :
    (clock v u).restrict (Ioo 0 t) = clock v t := by
  rw [clock,clock,restrict_withDensity measurableSet_Ioo,Measure.restrict_restrict_of_subset
    (Ioo_subset_Ioo le_rfl h)]

namespace Targets
variable {α : Type} [Fintype α] {K : Finset α} {A : Set (α → ℝ)} {i : α}

def marginal (K : Finset α) (v u : ℝ) (i : α) : Measure ℝ :=
  if i ∈ K then clock v u else Measure.dirac 0

instance marginal_finite (K : Finset α) (v u : ℝ) (i : α) :
    IsFiniteMeasure (marginal K v u i) := by unfold marginal; split <;> infer_instance

/-- Only the completed coordinates have clocks, the others are padded by zero. -/
def reference (K : Finset α) (v u : ℝ) : Measure (α → ℝ) :=
  Measure.pi (marginal K v u)

instance reference_finite (K : Finset α) (v u : ℝ) : IsFiniteMeasure (reference K v u) := by
  unfold reference
  infer_instance

theorem reference_start (v u : ℝ) :
    reference (∅ : Finset α) v u = Measure.dirac (fun _ => 0) := by
  apply Measure.pi_eq
  intro s hs
  by_cases h : ∀ i, (0:ℝ) ∈ s i
  · rw [Measure.dirac_apply_of_mem (show (fun _ => 0) ∈ univ.pi s from fun i _ => h i)]
    simp [marginal,h]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    have hn : (fun _ => (0:ℝ)) ∉ univ.pi s := fun he => hi (he i trivial)
    rw [Measure.dirac_apply,indicator_of_notMem hn]
    exact (Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [marginal,Measure.dirac_apply,hi])).symm

theorem reference_cut (K : Finset α) (v : ℝ) (h : t ≤ u) :
    (reference K v u).restrict {x | ∀ i ∈ K, x i ∈ Ioo 0 t} = reference K v t := by
  let D (i : α) := if i ∈ K then Ioo 0 t else univ
  have he : {x : α → ℝ | ∀ i ∈ K, x i ∈ Ioo 0 t} = univ.pi D := by
    ext x
    constructor
    · intro hx i _
      by_cases hi : i ∈ K <;> simp [D,hi,hx i]
    · intro hx i hi
      simpa [D,hi] using hx i trivial
  rw [he,reference,reference,Measure.restrict_pi_pi]
  congr 1
  funext i
  by_cases hi : i ∈ K <;> simp [marginal,hi,clock_cut v h]

theorem reference_insert (hi : i ∈ K) (v u : ℝ) :
    reference K v u = ((clock v u).prod (reference (K.erase i) v u)).map
      (fun z => Function.update z.2 i z.1) := by
  apply Measure.pi_eq
  intro s hs
  let D (j : α) := if j = i then univ else s j
  have he : (fun z : ℝ × (α → ℝ) => Function.update z.2 i z.1) ⁻¹' univ.pi s =
      s i ×ˢ univ.pi D := by
    ext z
    change Function.update z.2 i z.1 ∈ univ.pi s ↔ z.1 ∈ s i ∧ z.2 ∈ univ.pi D
    constructor
    · intro hz
      refine ⟨by simpa using hz i trivial,fun j _ => ?_⟩
      by_cases hj : j = i
      · simp [D,hj]
      · simpa [D,hj,Function.update_of_ne hj] using hz j trivial
    · rintro ⟨h₁,h₂⟩ j _
      by_cases hj : j = i
      · subst j; simpa using h₁
      · simpa [D,hj,Function.update_of_ne hj] using h₂ j trivial
  have hm : Measurable (fun z : ℝ × (α → ℝ) => Function.update z.2 i z.1) :=
    measurable_update'.comp (measurable_snd.prodMk measurable_fst)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),he,Measure.prod_prod,reference,
    Measure.pi_pi,← Finset.mul_prod_erase _ (fun j => marginal K v u j (s j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => marginal (K.erase i) v u j (D j)) (Finset.mem_univ i)]
  rw [show marginal K v u i = clock v u by simp [marginal,hi],
    show marginal (K.erase i) v u i (D i) = 1 by simp [D,marginal],one_mul]
  refine congrArg (clock v u (s i) * ·) (Finset.prod_congr rfl fun j hj => ?_)
  simp [D,marginal,(Finset.mem_erase.mp hj).1]

def latest (K : Finset α) (i : α) : Set (α → ℝ) :=
  {x | ∀ j ∈ K.erase i, x j ∈ Ioo 0 (x i)}

theorem latest_meas (K : Finset α) (i : α) : MeasurableSet (latest K i) :=
  (Measurable.forall fun j => Measurable.imp measurable_const
    ((measurableSet_lt measurable_const (measurable_pi_apply j)).mem.and
      (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)).mem)).setOf

omit [Fintype α] in
theorem latest_disjoint (K : Finset α) (A : Set (α → ℝ)) :
    (K : Set α).PairwiseDisjoint (fun i => A ∩ latest K i) := by
  rintro i hi j hj hn
  apply Set.disjoint_left.mpr
  rintro x ⟨_,hx⟩ ⟨_,hy⟩
  exact (hx j (Finset.mem_erase.mpr ⟨hn.symm,hj⟩)).2.not_ge
    (hy i (Finset.mem_erase.mpr ⟨hn,hi⟩)).2.le

theorem reference_latest (hi : i ∈ K) (hA : MeasurableSet A) (v u : ℝ) :
    reference K v u (A ∩ latest K i) =
      ∫⁻ t in Ioo 0 u, ENNReal.ofReal (γ v t) * reference (K.erase i) v t (slice A i t) := by
  let g (z : ℝ × (α → ℝ)) := Function.update z.2 i z.1
  have hm : Measurable g := measurable_update'.comp (measurable_snd.prodMk measurable_fst)
  have hs := (hA.inter (latest_meas K i)).preimage hm
  have he (t : ℝ) : Prod.mk t ⁻¹' (g ⁻¹' (A ∩ latest K i)) =
      slice A i t ∩ {x | ∀ j ∈ K.erase i, x j ∈ Ioo 0 t} := by
    ext x
    change (Function.update x i t ∈ A ∧
      ∀ j ∈ K.erase i, Function.update x i t j ∈ Ioo 0 (Function.update x i t i)) ↔
      Function.update x i t ∈ A ∧ ∀ j ∈ K.erase i, x j ∈ Ioo 0 t
    rw [Function.update_self]
    refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [reference_insert hi,Measure.map_apply hm (hA.inter (latest_meas K i)),Measure.prod_apply hs,
    clock,lintegral_withDensity_eq_lintegral_mul _
      (gamma_cont v).measurable.ennreal_ofReal (measurable_measure_prodMk_left hs)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  simp only [Pi.mul_apply,he,← Measure.restrict_apply (slice_meas i t hA),
    reference_cut _ v ht.2.le]

theorem reference_sum (K : Finset α) (hA : MeasurableSet A) (v u : ℝ) :
    ∑ i ∈ K, (∫⁻ t in Ioo 0 u, ENNReal.ofReal (γ v t) *
      reference (K.erase i) v t (slice A i t)) ≤ reference K v u A := by
  have he := measure_biUnion_finset (μ := reference K v u) (latest_disjoint K A)
    (fun i _ => hA.inter (latest_meas K i))
  rw [← Finset.sum_congr rfl (fun i hi => reference_latest hi hA v u),← he]
  exact measure_mono (iUnion₂_subset fun _ _ => inter_subset_left)

end Targets
end RsaFormal.ForceFront.Late
