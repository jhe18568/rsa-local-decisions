import SoftShelteringPoissonRain.Late.Targets

/-! # Weighted compensation for a marked success on an arbitrary side -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Late
open Window Midpoint

open Local
namespace Targets
variable {S : Scene} {α : Type}  (L : Targets S α) {u t v : ℝ} {n : ℕ}

abbrev law (S : Scene) := process S.window.spacetime

/-- Bounded nonnegative on the working interval and unchanged at the time of
a deleted input. The latter property will be proved from the greedy history. -/
def Past (S : Scene) (f : ℝ → Rain → ℝ) : Prop :=
  Measurable (Function.uncurry f) ∧ (∀ t a, 0 ≤ f t a) ∧
  (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 S.T, ∀ a, f t a ≤ C) ∧
  ∀ {n} (x : Row Pose (n+1)) (k : Fin (n+1)), f (x k).2 ⟨_,x⟩ = f (x k).2 (rest x k)

def ticks (i : α) (f : ℝ → Rain → ℝ) (u : ℝ) (a : Rain) :=
  ∑ j, if L.mark i a j ∧ (a.2 j).2 ∈ Ioo 0 u then f (a.2 j).2 a else 0

variable {f : ℝ → Rain → ℝ}

theorem ticks_meas (i : α) (hf : Past S f) (u : ℝ) : Measurable (L.ticks i f u) := by
  apply measurable_on_layers
  intro n
  exact Finset.measurable_fun_sum (f := fun (j : Fin n) (x : Row Pose n) =>
    if L.mark i ⟨n,x⟩ j ∧ (x j).2 ∈ Ioo 0 u then f (x j).2 ⟨_,x⟩ else 0) Finset.univ
    fun j _ => Measurable.ite ((L.mark_meas i j).inter (measurableSet_Ioo.preimage
      (measurable_pi_apply (X := fun _ => Drop Pose) j).snd)) (hf.1.comp ((measurable_pi_apply (X := fun _ => Drop Pose) j).snd.prodMk
      (measurable_layer _))) measurable_const

theorem ticks_nn (i : α) (hf : Past S f) (u : ℝ) (a : Rain) : 0 ≤ L.ticks i f u a :=
  Finset.sum_nonneg fun _ _ => ite_nonneg (hf.2.1 _ _) le_rfl

theorem ticks_int (i : α) (hf : Past S f) (hu : u ≤ S.T) :
    Integrable (L.ticks i f u) (law S) := by
  obtain ⟨C,hC,h⟩ := hf.2.2.1
  refine (integrable_const C).mono' (L.ticks_meas i hf u).aestronglyMeasurable ?_
  filter_upwards [S.distinct_arrivals] with a ha
  rw [Real.norm_of_nonneg (L.ticks_nn i hf u a),ticks]
  by_cases he : ∃ j, L.mark i a j ∧ (a.2 j).2 ∈ Ioo 0 u
  · obtain ⟨j,hj,ht⟩ := he
    rw [Finset.sum_eq_single j,ite_eq_left ⟨hj,ht⟩]
    · exact h _ ⟨ht.1.le,ht.2.le.trans hu⟩ _
    · exact fun k _ hk => ite_eq_right fun h' => hk (ha (L.mark_unique h'.1 hj))
    · simp
  · rw [Finset.sum_eq_zero (fun j _ => ite_eq_right (not_exists.mp he j))]
    exact hC

private def charge (i : α) (f : ℝ → Rain → ℝ) (u : ℝ) (z : Drop Pose × Rain) :=
  if z.1.1 ∈ L.legal i z.1.2 z.2 ∧ z.1.2 ∈ Ioo 0 u then ENNReal.ofReal (f z.1.2 z.2) else 0

private theorem charge_meas (i : α) (hf : Past S f) (u : ℝ) :
    Measurable (L.charge i f u) :=
  Measurable.ite (((L.legal_meas i).preimage
    ((measurable_fst.snd.prodMk measurable_snd).prodMk measurable_fst.fst)).inter
    (measurableSet_Ioo.preimage measurable_fst.snd))
    (hf.1.comp (measurable_fst.snd.prodMk measurable_snd)).ennreal_ofReal measurable_const

private theorem ticks_delete (i : α) (hf : Past S f) (u : ℝ) (a : Rain) :
    ENNReal.ofReal (L.ticks i f u a) =
    deletionSum (fun n z => L.charge i f u (z.1,⟨n,z.2⟩)) a := by
  obtain ⟨n,x⟩ := a
  cases n with
  | zero => simp [ticks,deletionSum]
  | succ n =>
    rw [ticks,ENNReal.ofReal_sum_of_nonneg
      (fun _ _ => ite_nonneg (hf.2.1 _ _) le_rfl),deletionSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hm : L.mark i ⟨_,x⟩ k ↔ (x k).1 ∈ L.legal i (x k).2 (rest x k) := by
      rw [mark,accepted_iff_free_on]
      exact and_comm
    simp only [hm,charge,hf.2.2.2 x k,rest]
    split <;> simp only [ENNReal.ofReal_zero]

private theorem charge_integral (i : α) (hf : Past S f) (hu : u ≤ S.T) (a : Rain) :
    (∫⁻ q, L.charge i f u (q,a) ∂S.window.spacetime) =
    ∫⁻ t in Ioo 0 u, ENNReal.ofReal (L.m i t a * f t a) := by
  have hm : Measurable (fun q => L.charge i f u (q,a)) :=
    (L.charge_meas i hf _).comp measurable_prodMk_right
  rw [spacetime,lintegral_prod_symm _ hm.aemeasurable, time,
    ← Measure.restrict_restrict_of_subset (show Ioo (0:ℝ) u ⊆ Ioo 0 S.T from
      Ioo_subset_Ioo le_rfl hu)]
  conv_rhs => rw [← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ Ioo 0 u
  · have he : (fun p => L.charge i f u ((p,t),a)) =
        (L.legal i t a).indicator (fun _ => ENNReal.ofReal (f t a)) := by
      ext p
      simp [charge,ht,indicator]
    have hs : MeasurableSet (L.legal i t a) :=
      (L.legal_meas i).preimage (measurable_prodMk_left (x := (t,a)))
    rw [he,indicator_of_mem ht,lintegral_indicator hs,lintegral_const,
      Measure.restrict_apply_univ,ENNReal.ofReal_mul (L.m_nn _ _ _),m,measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _),mul_comm]
  · simp [charge,ht,indicator]

theorem charge_int (i : α) (hf : Past S f) (hu : u ≤ S.T) :
    Integrable (fun z : ℝ × Rain => L.m i z.1 z.2 * f z.1 z.2)
      ((volume.restrict (Ioo 0 u)).prod (law S)) := by
  obtain ⟨C,_,hc⟩ := hf.2.2.1
  refine (integrable_const (S.window.μ.real (L.cell i) * C)).mono'
    ((L.m_meas i).mul hf.1).aestronglyMeasurable ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := law S)).ae
    (ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := u)))] with z hz
  rw [Real.norm_of_nonneg (mul_nonneg (L.m_nn _ _ _) (hf.2.1 _ _))]
  exact mul_le_mul (L.m_le _ _ _) (hc z.1 ⟨hz.1.le,hz.2.le.trans hu⟩ _) (hf.2.1 _ _)
    measureReal_nonneg

/-- Deleting the input label reduces the success constraint to a test on
the legal part of the selected cell. No thinning independence is used. -/
theorem compensate (i : α) (hf : Past S f) (hu : u ≤ S.T) :
    (∫ a, L.ticks i f u a ∂law S) =
    ∫ t in Ioo 0 u, ∫ a, L.m i t a * f t a ∂law S := by
  have hi := L.charge_int i hf hu
  have hn (z : ℝ × Rain) : 0 ≤ L.m i z.1 z.2 * f z.1 z.2 :=
    mul_nonneg (L.m_nn _ _ _) (hf.2.1 _ _)
  have hm : Measurable (fun z : ℝ × Rain => ENNReal.ofReal (L.m i z.1 z.2 * f z.1 z.2)) :=
    ((L.m_meas i).mul hf.1).ennreal_ofReal
  have hc := L.charge_meas i hf u
  rw [← integral_prod _ hi,← ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg (L.ticks_nn _ hf _)) (integral_nonneg hn),
    ofReal_integral_eq_lintegral_ofReal (L.ticks_int i hf hu)
      (Filter.Eventually.of_forall (L.ticks_nn _ hf _)),
    ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn),
    lintegral_prod_symm _ hm.aemeasurable]
  simp_rw [L.ticks_delete i hf u]
  rw [law,process_mecke _ hc,lintegral_lintegral_swap (f := fun q a =>
    L.charge i f u (q,a)) hc.aemeasurable]
  exact lintegral_congr (L.charge_integral i hf hu)

end Targets
end RsaFormal.ForceFront.Late
