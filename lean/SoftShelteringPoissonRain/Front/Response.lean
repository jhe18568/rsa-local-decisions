import SoftShelteringPoissonRain.Front.Field

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical

namespace RsaFormal.ForceFront.Window

variable {P : Type*} [MeasurableSpace P] {W : Window P}

/-- Open spacetime for the queried experiment. -/
def active (x : ℝ) (b : W.Query) : Set (Drop P) :=
  {q | W.left q.1 < x ∧ q.2 ∈ Ioo 0 (b q.1)}

/-- An accepted drop must be entirely to the left and have an uncut query clock. -/
def eligible (x : ℝ) (b : W.Query) : Set (Drop P) :=
  {q | q.2 ∈ Ioo 0 W.T ∧ W.right q.1 < x ∧ b q.1 = W.T}

def admissible (x : ℝ) (b : W.Query) (a : Record P) : Prop :=
  compatible W.C a ∧ inside (eligible x b) a

theorem active_meas (x : ℝ) (b : W.Query) : MeasurableSet (active x b) :=
  (measurableSet_lt (W.ml.comp measurable_fst) measurable_const).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (b.meas.comp measurable_fst)))

theorem eligible_meas (x : ℝ) (b : W.Query) : MeasurableSet (eligible x b) :=
  (measurableSet_Ioo.preimage measurable_snd).inter
    ((measurableSet_lt (W.mr.comp measurable_fst) measurable_const).inter
      (measurableSet_eq_fun (b.meas.comp measurable_fst) measurable_const))

theorem eligible_active (x : ℝ) (b : W.Query) : eligible x b ⊆ active x b := by
  intro q h
  exact ⟨(W.order q.1).trans_lt h.2.1, h.2.2.symm ▸ h.1⟩

/-- The exact length of a vertical time section. The two choices at
its upper endpoint give the same Lebesgue measure. -/
theorem hole_fiber (x : ℝ) (b : W.Query) (a : Record P) (p : P) :
    W.time (Prod.mk p ⁻¹' hole W.C (active x b) a) =
      ENNReal.ofReal (if W.left p < x then b.block a p else 0) := by
  rw [time, Measure.restrict_apply' measurableSet_Ioo]
  by_cases hp : W.left p < x
  · rw [ite_eq_left hp]
    have lo : Ioo 0 (b.block a p) ⊆ (Prod.mk p ⁻¹' hole W.C (active x b) a) ∩ Ioo 0 W.T := by
      intro t ht
      have m := (b.le_block a p t).mp ht.2.le
      refine ⟨⟨⟨hp,ht.1,ht.2.trans_le (b.block_le a p)⟩,fun i hit => ?_⟩,
        ht.1,ht.2.trans_le ((b.block a).bounds p).2⟩
      exact (le_max_iff.mp (m.2 i hit)).resolve_left ht.1.not_ge
    have hi : (Prod.mk p ⁻¹' hole W.C (active x b) a) ∩ Ioo 0 W.T ⊆ Ioc 0 (b.block a p) := by
      rintro t ⟨⟨h,h'⟩,ht⟩
      exact ⟨ht.1,(b.le_block a p t).mpr ⟨h.2.2.le,fun i hit =>
        (h' i hit).trans (le_max_right _ _)⟩⟩
    exact le_antisymm (by simpa only [Real.volume_Ioc,sub_zero] using measure_mono (μ := volume) hi)
      (by simpa only [Real.volume_Ioo,sub_zero] using measure_mono (μ := volume) lo)
  · simp [hole,active,hp,Set.preimage]

theorem hole_charge (x : ℝ) (b : W.Query) (a : Record P) :
    W.spacetime.real (hole W.C (active x b) a) = charge x (b.block a) := by
  have hm : MeasurableSet (hole W.C (active x b) a) :=
    (hole_meas W.C _ (active_meas x b)).preimage (measurable_prodMk_right (y := a))
  rw [Measure.real, spacetime, Measure.prod_apply hm, charge,
    integral_eq_lintegral_of_nonneg_ae _ (charge_integrable x (b.block a)).aestronglyMeasurable]
  · simp_rw [hole_fiber x b a]
  · filter_upwards with p
    simp only [Pi.zero_apply]
    split
    · exact ((b.block a).bounds p).1
    · exact le_rfl

def marks (g : Mark P) (a : Record P) := ∏ i, ENNReal.ofReal (g (a.2 i))

theorem marks_meas (g : Mark P) : Measurable (marks g) :=
  measurable_on_layers fun n =>
    Finset.measurable_fun_prod (f := fun (i : Fin n) (x : Fin n → Drop P) => ENNReal.ofReal (g (x i))) Finset.univ
      fun i _ => (g.meas.comp (measurable_pi_apply i)).ennreal_ofReal

theorem marks_le_one (g : Mark P) (a : Record P) : marks g a ≤ 1 :=
  Finset.prod_le_one fun i _ => ENNReal.ofReal_le_one.mpr (g.bounds (a.2 i)).2

def score (g : Mark P) (x : ℝ) (b : W.Query) (a : Record P) :=
  if inside (eligible x b) a then marks g a else 0

theorem score_meas (g : Mark P) (x : ℝ) (b : W.Query) : Measurable (score g x b) :=
  Measurable.ite (inside_meas _ (eligible_meas x b)) (marks_meas g) measurable_const


def weight (g : Mark P) (x : ℝ) (b : W.Query) (a : Record P) :=
  if admissible x b a then marks g a * ENNReal.ofReal (Real.exp (-charge x (b.block a))) else 0

variable [Inhabited P]

/-- Raw definition. All subsequent identities start from this expectation. -/
def responseN (g : Mark P) (x : ℝ) (b : W.Query) : ℝ≥0∞ :=
  ∫⁻ a, score g x b (accepted W.C (active x b) a) ∂process W.spacetime

def response (g : Mark P) (x : ℝ) (b : W.Query) : ℝ := (responseN g x b).toReal

theorem responseN_le_one (g : Mark P) (x : ℝ) (b : W.Query) : responseN g x b ≤ 1 := by
  rw [responseN]
  apply le_trans (b := ∫⁻ _ : Record P, (1 : ℝ≥0∞) ∂process W.spacetime)
  · apply lintegral_mono
    intro a
    dsimp only [score]
    split
    · apply marks_le_one
    · exact zero_le_one
  · simp

theorem response_bounds (g : Mark P) (x : ℝ) (b : W.Query) :
    response g x b ∈ Icc (0 : ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg, (ENNReal.toReal_mono ENNReal.one_ne_top
    (responseN_le_one g x b)).trans_eq ENNReal.toReal_one⟩

theorem ofReal_response (g : Mark P) (x : ℝ) (b : W.Query) :
    ENNReal.ofReal (response g x b) = responseN g x b :=
  ENNReal.ofReal_toReal ((responseN_le_one g x b).trans_lt ENNReal.one_lt_top).ne

/-- The same computation permits a measurable test of the accepted table. -/
theorem weighted_law (g : Mark P) (x : ℝ) (b : W.Query)
    {F : Record P → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ a, F (accepted W.C (active x b) a) * score g x b (accepted W.C (active x b) a)
      ∂process W.spacetime) = ∫⁻ a, F a * weight g x b a ∂tables W.spacetime := by
  rw [density W.C _ W.spacetime (active_meas x b) W.no_time_atoms
    (F := fun a => F a * score g x b a) (hF.mul (score_meas g x b))]
  apply lintegral_congr
  intro a
  rw [hole_charge, score, weight, admissible]
  by_cases h : inside (eligible x b) a
  · have hd : inside (active x b) a := fun i => eligible_active x b (h i)
    by_cases hc : compatible W.C a <;> simp [h,hd,hc,mul_assoc]
  · simp [h]

theorem response_tables (g : Mark P) (x : ℝ) (b : W.Query) :
    responseN g x b = ∫⁻ a, weight g x b a ∂tables W.spacetime := by
  simpa only [one_mul,responseN] using
    weighted_law g x b (F := fun _ => 1) measurable_const

section Parameter

variable {Y : Type*} [MeasurableSpace Y]
    {x : Y → ℝ} {b : Y → W.Query}

omit [Inhabited P] in
theorem admissible_meas (hx : Measurable x)
    (hb : Measurable fun z : Y × P => b z.1 z.2) :
    MeasurableSet {z : Y × Record P | admissible (x z.1) (b z.1) z.2} := by
  refine ((compatible_meas W.C).preimage measurable_snd).inter ?_
  apply measurable_cloud_sections
  intro n
  change MeasurableSet {z : Y × (Fin n → Drop P) | ∀ i, (z.2 i).2 ∈ Ioo 0 W.T ∧
    W.right (z.2 i).1 < x z.1 ∧ b z.1 (z.2 i).1 = W.T}
  apply Measurable.setOf
  apply Measurable.forall
  intro i
  have hi : Measurable (fun z : Y × (Fin n → Drop P) => z.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact (measurableSet_Ioo.preimage hi.snd).mem.and
    ((measurableSet_lt (W.mr.comp hi.fst) (hx.comp measurable_fst)).mem.and
      (measurableSet_eq_fun (hb.comp (measurable_fst.prodMk hi.fst)) measurable_const).mem)

omit [Inhabited P] in
theorem weight_meas (g : Mark P) (hx : Measurable x)
    (hb : Measurable fun z : Y × P => b z.1 z.2) :
    Measurable (fun z : Y × Record P => weight g (x z.1) (b z.1) z.2) := by
  refine Measurable.ite (admissible_meas hx hb)
    (((marks_meas g).comp measurable_snd).mul (Measurable.ennreal_ofReal
      (Measurable.exp (Measurable.neg ?_)))) measurable_const
  exact charge_meas (x := fun z : Y × Record P => x z.1) (hx.comp measurable_fst)
    (b := fun z : Y × Record P => (b z.1).block z.2)
    (Query.block_meas (b := fun z : Y × Record P => b z.1)
      (hb.comp (measurable_fst.fst.prodMk measurable_snd)) measurable_snd)

theorem responseN_meas (g : Mark P) (hx : Measurable x)
    (hb : Measurable fun z : Y × P => b z.1 z.2) :
    Measurable (fun z => responseN g (x z) (b z)) := by
  simp_rw [response_tables]
  exact (weight_meas g hx hb).lintegral_prod_right'

theorem response_meas (g : Mark P) (hx : Measurable x)
    (hb : Measurable fun z : Y × P => b z.1 z.2) :
    Measurable (fun z => response g (x z) (b z)) := (responseN_meas g hx hb).ennreal_toReal

end Parameter
end RsaFormal.ForceFront.Window
