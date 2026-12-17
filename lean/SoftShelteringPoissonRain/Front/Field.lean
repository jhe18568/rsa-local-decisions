import SoftShelteringPoissonRain.Front.History

/-! # Physical clocks and the two spatial fronts

A query is an actual Borel representative, independent of the cut position.
No measurable structure on a function space is used. Families of queries
are handled by joint measurability of their evaluations. -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical

namespace RsaFormal.ForceFront

variable {P : Type*} [MeasurableSpace P]

structure Window (P : Type*) [MeasurableSpace P] where
  μ : Measure P
  finite : IsFiniteMeasure μ
  T : ℝ
  pos : 0 < T
  C : Collision P
  left : P → ℝ
  right : P → ℝ
  ml : Measurable left
  mr : Measurable right
  order : ∀ p, left p ≤ right p
  overlap : ∀ {p q}, C.hit p q → left p < right q

attribute [instance] Window.finite

structure Mark (P : Type*) [MeasurableSpace P] where
  val : Drop P → ℝ
  meas : Measurable val
  bounds : ∀ z, val z ∈ Icc (0 : ℝ) 1

instance : CoeFun (Mark P) (fun _ => Drop P → ℝ) := ⟨Mark.val⟩

namespace Window

variable (W : Window P)

def time : Measure ℝ := volume.restrict (Ioo 0 W.T)

instance : IsFiniteMeasure W.time := by unfold time; infer_instance

theorem time_mass : W.time.real univ = W.T := by
  rw [time, measureReal_restrict_apply_univ, Real.volume_real_Ioo, sub_zero,
    max_eq_left W.pos.le]

/-- Unit intensity on the pose domain times the full physical time interval. -/
def spacetime : Measure (Drop P) := W.μ.prod W.time

instance : IsFiniteMeasure W.spacetime := by unfold spacetime; infer_instance

theorem no_time_atoms (u : ℝ) : W.spacetime (Prod.snd ⁻¹' {u}) = 0 := by
  have e : (Prod.snd ⁻¹' {u} : Set (Drop P)) = univ ×ˢ {u} := by ext; simp
  rw [e,spacetime,Measure.prod_prod,time,measure_singleton,mul_zero]

theorem ae_time : ∀ᵐ q ∂W.spacetime, q.2 ∈ Ioo 0 W.T :=
  (Measure.quasiMeasurePreserving_snd (μ := W.μ) (ν := W.time)).ae
    (ae_restrict_mem measurableSet_Ioo)

structure Query where
  val : P → ℝ
  meas : Measurable val
  bounds : ∀ p, val p ∈ Icc 0 W.T

instance : CoeFun W.Query (fun _ => P → ℝ) := ⟨Query.val⟩

def full : W.Query := ⟨fun _ => W.T, measurable_const, fun _ => ⟨W.pos.le, le_rfl⟩⟩

variable {W} {Y : Type*} [MeasurableSpace Y]

/-- On genuine proposals, clipping at zero in these definitions is inert. -/
def Query.cut (b : W.Query) (q : Drop P) : W.Query where
  val p := if W.C.hit p q.1 then min (b p) (max 0 q.2) else b p
  meas := Measurable.ite (W.C.meas.preimage measurable_prodMk_right)
    (b.meas.min measurable_const) b.meas
  bounds p := by
    split
    · exact ⟨le_min (b.bounds p).1 (le_max_left _ _), (min_le_left _ _).trans (b.bounds p).2⟩
    · exact b.bounds p

theorem Query.le_cut (b : W.Query) (q : Drop P) (p : P) (u : ℝ) :
    u ≤ b.cut q p ↔ u ≤ b p ∧ (W.C.hit p q.1 → u ≤ max 0 q.2) := by
  by_cases h : W.C.hit p q.1 <;> simp [cut,h]

theorem Query.cut_meas (b : W.Query) :
    Measurable (fun z : Drop P × P => b.cut z.1 z.2) :=
  Measurable.ite (W.C.meas.preimage (measurable_snd.prodMk measurable_fst.fst))
    ((b.meas.comp measurable_snd).min (measurable_const.max measurable_fst.snd))
    (b.meas.comp measurable_snd)

private def stop (b : W.Query) (a : Record P) (p : P) :=
  sInf (insert (b p) (range fun i => if W.C.hit p (a.2 i).1 then max 0 (a.2 i).2 else b p))

private theorem le_stop (b : W.Query) (a : Record P) (p : P) (u : ℝ) :
    u ≤ stop b a p ↔ u ≤ b p ∧ ∀ i, W.C.hit p (a.2 i).1 → u ≤ max 0 (a.2 i).2 := by
  rw [stop, le_csInf_iff ((finite_range _).insert _).bddBelow (insert_nonempty _ _)]
  simp only [forall_mem_insert, forall_mem_range]
  refine and_congr_right fun hu => forall_congr' fun i => ?_
  split <;> simp_all

private theorem stop_meas {b : Y → W.Query} (hb : Measurable fun z : Y × P => b z.1 z.2)
    {a : Y → Record P} (ha : Measurable a) : Measurable fun z : Y × P => stop (b z.1) (a z.1) z.2 := by
  apply measurable_of_Ici
  intro u
  have hc : MeasurableSet {z : P × Record P |
      ∀ i, W.C.hit z.1 (z.2.2 i).1 → u ≤ max 0 (z.2.2 i).2} := by
    apply measurable_cloud_sections
    intro n
    change MeasurableSet {z : P × (Fin n → Drop P) |
      ∀ i, W.C.hit z.1 (z.2 i).1 → u ≤ max 0 (z.2 i).2}
    apply Measurable.setOf
    refine Measurable.forall fun i => Measurable.imp ?_ ?_
    · exact W.C.meas.mem.comp (measurable_fst.prodMk
        ((measurable_pi_apply i).comp measurable_snd).fst)
    · exact (measurableSet_le measurable_const
        (measurable_const.max ((measurable_pi_apply (X := fun _ => Drop P) i).comp measurable_snd).snd)).mem
  simp only [preimage, mem_Ici, le_stop]
  exact (measurableSet_le measurable_const hb).inter
    (hc.preimage (measurable_snd.prodMk (ha.comp measurable_fst)))

/-- Truncate once at the first conflicting physical clock of the whole table. -/
def Query.block (b : W.Query) (a : Record P) : W.Query where
  val := stop b a
  meas := (stop_meas (b := fun _ : Unit => b) (b.meas.comp measurable_snd)
    (a := fun _ => a) measurable_const).comp (measurable_prodMk_left (x := ()))
  bounds p := ⟨(le_stop b a p 0).mpr ⟨(b.bounds p).1, fun _ _ => le_max_left _ _⟩,
    ((le_stop b a p _).mp le_rfl).1.trans (b.bounds p).2⟩

theorem Query.le_block (b : W.Query) (a : Record P) (p : P) (u : ℝ) :
    u ≤ b.block a p ↔ u ≤ b p ∧ ∀ i, W.C.hit p (a.2 i).1 → u ≤ max 0 (a.2 i).2 :=
  le_stop b a p u

theorem Query.block_meas {b : Y → W.Query} (hb : Measurable fun z : Y × P => b z.1 z.2)
    {a : Y → Record P} (ha : Measurable a) :
    Measurable fun z : Y × P => (b z.1).block (a z.1) z.2 := stop_meas hb ha

theorem Query.block_le (b : W.Query) (a : Record P) (p : P) : b.block a p ≤ b p :=
  ((b.le_block a p _).mp le_rfl).1

theorem Query.block_eq (b : W.Query) (a : Record P) {p : P}
    (h : ∀ i, ¬ W.C.hit p (a.2 i).1) : b.block a p = b p :=
  le_antisymm (b.block_le a p) ((b.le_block a p _).mpr ⟨le_rfl,fun i h' => (h i h').elim⟩)

theorem Query.cut_eq (b : W.Query) (q : Drop P) {p : P} (h : ¬ W.C.hit p q.1) :
    b.cut q p = b p := by simp [cut,h]

/-- The old query must still have its *full* lifetime. Even a later
conflicting retained arrival forbids simultaneous acceptance. -/
theorem Query.cut_full (b : W.Query) {q : Drop P} (hq : q.2 ∈ Ioo 0 W.T) (p : P) :
    b.cut q p = W.T ↔ b p = W.T ∧ ¬ W.C.hit p q.1 := by
  constructor
  · intro h
    have m := (b.le_cut q p W.T).mp h.ge
    exact ⟨le_antisymm (b.bounds p).2 m.1,fun hit =>
      hq.2.not_ge ((max_eq_right hq.1.le) ▸ m.2 hit)⟩
  · rintro ⟨he,hn⟩
    exact (b.cut_eq q hn).trans he

theorem Query.block_full (b : W.Query) {a : Record P} (ha : ∀ i, (a.2 i).2 ∈ Ioo 0 W.T)
    (p : P) :
    b.block a p = W.T ↔ b p = W.T ∧ ∀ i, ¬ W.C.hit p (a.2 i).1 := by
  constructor
  · intro h
    have m := (b.le_block a p W.T).mp h.ge
    refine ⟨le_antisymm (b.bounds p).2 m.1, fun i hit => ?_⟩
    exact (ha i).2.not_ge ((max_eq_right (ha i).1.le) ▸ m.2 i hit)
  · rintro ⟨he,hn⟩
    exact (b.block_eq a hn).trans he

/-- Accumulated loss on the activated poses. -/
def charge (x : ℝ) (b : W.Query) :=
  ∫ p, if W.left p < x then b p else 0 ∂W.μ

def E (x y : ℝ) (b : W.Query) := Real.exp (charge x b - charge y b)

theorem charge_meas {x : Y → ℝ} (hx : Measurable x) {b : Y → W.Query}
    (hb : Measurable fun z : Y × P => b z.1 z.2) :
    Measurable (fun z => charge (x z) (b z)) :=
  (Measurable.ite (measurableSet_lt (W.ml.comp measurable_snd) (hx.comp measurable_fst))
    hb measurable_const).stronglyMeasurable.integral_prod_right'.measurable

theorem Query.integrable (b : W.Query) : Integrable b W.μ :=
  (integrable_const W.T).mono' b.meas.aestronglyMeasurable (Filter.Eventually.of_forall fun p =>
    (Real.norm_of_nonneg (b.bounds p).1).trans_le (b.bounds p).2)

theorem charge_integrable (x : ℝ) (b : W.Query) :
    Integrable (fun p => if W.left p < x then b p else 0) W.μ :=
  b.integrable.indicator (measurableSet_lt W.ml measurable_const)

theorem charge_nonneg (x : ℝ) (b : W.Query) : 0 ≤ charge x b :=
  integral_nonneg fun p => by split; exact (b.bounds p).1; exact le_rfl

theorem charge_diff {x y : ℝ} (h : x ≤ y) (b : W.Query) :
    charge y b - charge x b =
      ∫ p, if W.left p ∈ Ico x y then b p else 0 ∂W.μ := by
  rw [charge, charge, ← integral_sub (charge_integrable _ _) (charge_integrable _ _)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [mem_Ico]
  split_ifs <;> simp_all <;> grind

theorem charge_mono {x y : ℝ} (h : x ≤ y) (b : W.Query) : charge x b ≤ charge y b := by
  rw [← sub_nonneg, charge_diff h]
  exact integral_nonneg fun p => by split; exact (b.bounds p).1; exact le_rfl

theorem E_eq {x y : ℝ} (h : x ≤ y) (b : W.Query) :
    E x y b = Real.exp (-(∫ p, if W.left p ∈ Ico x y then b p else 0 ∂W.μ)) := by
  rw [E, ← charge_diff h, neg_sub]

theorem E_le_one {x y : ℝ} (h : x ≤ y) (b : W.Query) : E x y b ≤ 1 :=
  Real.exp_le_one_iff.mpr (sub_nonpos.mpr (charge_mono h b))

end Window
end RsaFormal.ForceFront
