import SoftShelteringPoissonRain.Midpoint.Scalar
import SoftShelteringPoissonRain.Front.Field

/-! # Replacement of one physical time at a time

The error of coordinate i is integrated in the other, possibly already
discretised, coordinates. Their convexity permits replacing those integrations
by the original ones. The cost at time zero has a factor 1/T because it is
written with the original redundant time coordinate still present.
-/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Midpoint
open Window

variable {P : Type*} [MeasurableSpace P] {W : Window P} {n : ℕ}
    {l : Cells} {h : ℝ}

abbrev Row (P : Type*) (n : ℕ) := Fin n → Drop P

def mixed (W : Window P) (l : Cells) (s : Finset (Fin n)) (i : Fin n) :=
  if i ∈ s then W.μ.prod (nodes l) else W.spacetime

instance (s : Finset (Fin n)) (i : Fin n) : IsFiniteMeasure (mixed W l s i) := by
  unfold mixed
  split <;> infer_instance

/-- Convexity with respect to one time, for every choice of the remaining
coordinates including ties and zero times. -/
def Separate (f : Row P n → ℝ) := ∀ i v p,
  ConvexOn ℝ (Ici 0) fun t => f (Function.update v i (p,t))

theorem update_meas {X : Type*} [MeasurableSpace X] (i : Fin n) {v : X → Row P n}
    {q : X → Drop P} (hv : Measurable v) (hq : Measurable q) :
    Measurable (fun x => Function.update (v x) i (q x)) := by
  apply Measurable.of_eval
  intro j
  by_cases e : j = i
  · simp only [e,Function.update_self]; exact hq
  · simp only [Function.update_of_ne e]
    exact (measurable_pi_apply j).comp hv

private theorem compare_row [Inhabited P] {μ ν : Fin n → Measure (Drop P)}
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
    (i : Fin n) (hrest : ∀ j, j ≠ i → μ j = ν j)
    {f g : Row P n → ℝ} (hf : Integrable f (Measure.pi μ)) (hg : Integrable g (Measure.pi ν))
    (h : ∀ v : Row P n,
      (∫ q, f (Function.update v i q) ∂μ i) ≤ ∫ q, g (Function.update v i q) ∂ν i) :
    (∫ v, f v ∂Measure.pi μ) ≤ ∫ v, g v ∂Measure.pi ν := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ => Drop P) i
    have ha := MeasurePreserving.symm e (measurePreserving_piFinSuccAbove μ i)
    have hb := MeasurePreserving.symm e (measurePreserving_piFinSuccAbove ν i)
    have hr : (fun j => μ (i.succAbove j)) = (fun j => ν (i.succAbove j)) :=
      funext fun j => hrest _ (i.succAbove_ne j)
    have hfa := ha.integrable_comp_of_integrable hf
    have hgb := hb.integrable_comp_of_integrable hg
    rw [← ha.integral_comp' f, ← hb.integral_comp' g,
      integral_prod_symm (fun z => f (e.symm z)) hfa,
      integral_prod_symm (fun z => g (e.symm z)) hgb, hr]
    have hfi := hfa.integral_prod_right
    rw [hr] at hfi
    refine integral_mono hfi hgb.integral_prod_right fun v => ?_
    let v' : Row P (n+1) := i.insertNth (α := fun _ => Drop P) default v
    have hv (q : Drop P) : e.symm (q,v) = Function.update v' i q := by
      have hq := i.insertNth_removeNth (α := fun _ => Drop P) q v'
      simp only [v', Fin.removeNth_insertNth] at hq
      exact hq
    dsimp only [Function.comp_apply]
    simp_rw [hv]
    exact h v'

section Hybrid
variable [Inhabited P] (hl : Mesh h 0 W.T l)

include hl in
/-- Rounding any subset of the times can only lower mass. -/
theorem mixed_le {f : Row P n → ℝ} (hm : Measurable f) {K : ℝ} (hf : ∀ v, f v ∈ Icc 0 K)
    (hc : Separate f) (s : Finset (Fin n)) :
    (∫ v, f v ∂Measure.pi (mixed W l s)) ≤ ∫ v, f v ∂iidArray W.spacetime n := by
  induction s using Finset.induction_on with
  | empty => unfold mixed; simp [iidArray]
  | @insert i s hi ih =>
    refine le_trans (compare_row i (fun j hj => by simp [mixed,hj])
      (bounded_integrable hm hf) (bounded_integrable hm hf) ?_) ih
    intro v
    have hv : Measurable (fun q => f (Function.update v i q)) :=
      hm.comp (update_meas i measurable_const measurable_id)
    simp only [mixed, Finset.mem_insert, true_or,hi,↓reduceIte,spacetime]
    have h₁ := bounded_integrable (μ := W.μ.prod (nodes l)) hv (fun q => hf _)
    have h₂ := bounded_integrable (μ := W.μ.prod W.time) hv (fun q => hf _)
    rw [integral_prod _ h₁,integral_prod _ h₂]
    exact integral_mono h₁.integral_prod_left h₂.integral_prod_left fun p =>
      midpoint_le hl le_rfl W.pos.le (hc i v p)
        (hv.comp measurable_prodMk_left) (fun _ => hf _)

variable {f : Row P n → ℝ}

/-- Spread a boundary term over an unused time coordinate. Its integral
is unchanged since the original time measure has mass T. -/
def cost (W : Window P) (D : P → ℝ) (f : Row P n → ℝ) (i : Fin n) (v : Row P n) :=
  D (v i).1 / W.T * f (Function.update v i ((v i).1,0))

omit [Inhabited P] in
theorem cost_meas {D : P → ℝ} (hD : Measurable D) (hm : Measurable f)
    (i : Fin n) : Measurable (cost W D f i) := by
  have hi : Measurable (fun v : Row P n => (v i).1) := (measurable_pi_apply i).fst
  exact ((hD.comp hi).div_const _).mul
    (hm.comp (update_meas i measurable_id (hi.prodMk measurable_const)))

omit [Inhabited P] in
theorem cost_bounds {D : P → ℝ} {B : ℝ} (hD : ∀ p, D p ∈ Icc 0 B)
    (hf : ∀ v, f v ∈ Icc 0 1) (i : Fin n) (v : Row P n) :
    cost W D f i v ∈ Icc 0 (B / W.T) := by
  have he := div_nonneg (hD (v i).1).1 W.pos.le
  exact ⟨mul_nonneg he (hf _).1, (mul_le_of_le_one_right he
    (hf _).2).trans (div_le_div_of_nonneg_right (hD _).2 W.pos.le)⟩

omit [Inhabited P] in
theorem cost_convex {D : P → ℝ} (hD : ∀ p, 0 ≤ D p) (hc : Separate f) (i : Fin n) :
    Separate (cost W D f i) := by
  intro j v p
  by_cases he : i = j
  · subst j
    simp only [cost, Function.update_self,Function.update_idem]
    exact convexOn_const _ (convex_Ici _)
  · simp only [cost,Function.update_of_ne he,Function.update_comm (Ne.symm he)]
    exact (hc j (Function.update v i ((v i).1,0)) p).smul (div_nonneg (hD _) W.pos.le)

/-- One comparison in the telescoping sum. The integrand on the exact
side includes the frozen charge for this coordinate alone. -/
private theorem replace_one {D : P → ℝ} {B : ℝ} (hd : Measurable D)
    (hD : ∀ p, D p ∈ Icc 0 B) (hm : Measurable f) (hf : ∀ v, f v ∈ Icc 0 1)
    {α β : ℝ} (hs : ∀ i v p,
      (∫ t, f (Function.update v i (p,t)) ∂W.time) -
      (∫ t, f (Function.update v i (p,t)) ∂nodes l) ≤
        α * (D p * f (Function.update v i (p,0))) +
        β * ∫ t, f (Function.update v i (p,t)) ∂W.time) (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s) :
    (1-β) * (∫ v, f v ∂Measure.pi (mixed W l s)) -
      α * (∫ v, cost W D f i v ∂Measure.pi (mixed W l s)) ≤
    ∫ v, f v ∂Measure.pi (mixed W l (insert i s)) := by
  let c := cost W D f i
  have hu : Measurable c := cost_meas hd hm i
  have hb (v) : c v ∈ Icc 0 (B/W.T) := cost_bounds hD hf i v
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub ((bounded_integrable hm hf).const_mul _)
    ((bounded_integrable hu hb).const_mul _)]
  refine compare_row i (fun j hj => by simp [mixed,hj])
    (((bounded_integrable hm hf).const_mul _).sub ((bounded_integrable hu hb).const_mul _))
    (bounded_integrable hm hf) ?_
  intro v
  have hv : Measurable (fun q => f (Function.update v i q)) :=
    hm.comp (update_meas i measurable_const measurable_id)
  have hv' : Measurable (fun q => c (Function.update v i q)) :=
    hu.comp (update_meas i measurable_const measurable_id)
  simp only [mixed, Finset.mem_insert, true_or,hi,↓reduceIte,spacetime]
  have h₁ := bounded_integrable (μ := W.μ.prod W.time) hv (fun q => hf _)
  have h₂ := bounded_integrable (μ := W.μ.prod (nodes l)) hv (fun q => hf _)
  have h₃ := bounded_integrable (μ := W.μ.prod W.time) hv' (fun q => hb _)
  have h₄ : Integrable (fun q => (1-β)*f (Function.update v i q) - α * c (Function.update v i q))
      (W.μ.prod W.time) := (h₁.const_mul _).sub (h₃.const_mul (α))
  rw [integral_prod _ h₄,integral_prod _ h₂]
  refine integral_mono h₄.integral_prod_left h₂.integral_prod_left fun p => ?_
  have hfi := bounded_integrable (μ := W.time) (f := fun t => f (Function.update v i (p,t)))
    (hv.comp measurable_prodMk_left) (fun _ => hf _)
  have hci := bounded_integrable (μ := W.time) (f := fun t => c (Function.update v i (p,t)))
    (hv'.comp measurable_prodMk_left) (fun _ => hb _)
  have he' : (∫ t, c (Function.update v i (p,t)) ∂W.time) =
      D p * f (Function.update v i (p,0)) := by
    simp only [c,cost,Function.update_self,Function.update_idem,integral_const,time_mass,smul_eq_mul]
    have := W.pos
    field_simp
  dsimp only
  rw [integral_sub (hfi.const_mul _) (hci.const_mul _),integral_const_mul,integral_const_mul,he']
  linarith only [hs i v p]

include hl in
/-- Tensorise a scalar error with separate pinned-at-zero and integrated terms. -/
theorem tensor_cost {D : P → ℝ} {B : ℝ} (hd : Measurable D)
    (hD : ∀ p, D p ∈ Icc 0 B) (hm : Measurable f) (hf : ∀ v, f v ∈ Icc 0 1)
    (hc : Separate f)
    {α β : ℝ} (hs : ∀ i v p,
      (∫ t, f (Function.update v i (p,t)) ∂W.time) -
      (∫ t, f (Function.update v i (p,t)) ∂nodes l) ≤
        α * (D p * f (Function.update v i (p,0))) +
        β * ∫ t, f (Function.update v i (p,t)) ∂W.time) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (∫ v, f v ∂iidArray W.spacetime n) - (∫ v, f v ∂iidArray (W.μ.prod (nodes l)) n) ∈
      Icc 0 (α * (∫ v, ∑ i, cost W D f i v ∂iidArray W.spacetime n) +
        β * n * ∫ v, f v ∂iidArray W.spacetime n) := by
  have aux (s : Finset (Fin n)) :
      (∫ v, f v ∂iidArray W.spacetime n) - (∫ v, f v ∂Measure.pi (mixed W l s)) ≤
        α * (∑ i ∈ s, ∫ v, cost W D f i v ∂iidArray W.spacetime n) +
        β * s.card * ∫ v, f v ∂iidArray W.spacetime n := by
    induction s using Finset.induction_on with
    | empty => unfold mixed; simp [iidArray]
    | @insert i s hi ih =>
      have h₁ := replace_one hd hD hm hf hs s i hi
      have h₂ := mixed_le hl (cost_meas (W := W) hd hm i) (cost_bounds hD hf i)
        (cost_convex (fun p => (hD p).1) hc i) s
      rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      linarith only [ih,h₁,mul_le_mul_of_nonneg_left h₂ hα,
        mul_le_mul_of_nonneg_left (mixed_le hl hm hf hc s) hβ]
  have low := mixed_le hl hm hf hc Finset.univ
  have up := aux Finset.univ
  unfold mixed at low up
  simp only [Finset.mem_univ, ↓reduceIte] at low up
  rw [integral_finsetSum (f := cost W D f) Finset.univ
    (fun i _ => bounded_integrable (cost_meas hd hm i) (cost_bounds hD hf i))]
  rw [Finset.card_univ,Fintype.card_fin] at up
  exact ⟨sub_nonneg.mpr low,up⟩

include hl in
theorem tensor_error {D : P → ℝ} {B : ℝ} (hd : Measurable D)
    (hD : ∀ p, D p ∈ Icc 0 B) (hm : Measurable f) (hf : ∀ v, f v ∈ Icc 0 1)
    (hc : Separate f)
    (ha : ∀ i v p, AntitoneOn (fun t => f (Function.update v i (p,t))) (Ici 0))
    (hs : ∀ i v p t, 0 < t →
      f (Function.update v i (p,0)) - (D p * f (Function.update v i (p,0))) * t ≤
        f (Function.update v i (p,t))) :
    (∫ v, f v ∂iidArray W.spacetime n) - (∫ v, f v ∂iidArray (W.μ.prod (nodes l)) n) ∈
      Icc 0 (h^2/8 * ∫ v, ∑ i, cost W D f i v ∂iidArray W.spacetime n) := by
  have hscalar (i : Fin n) (v : Row P n) (p : P) :=
    (midpoint_error hl W.pos.le (hc i v p)
      (hm.comp (update_meas i measurable_const measurable_prodMk_left))
      (fun _ => hf _) (ha i v p) (mul_nonneg (hD p).1 (hf _).1) (hs i v p)).2
  have h := tensor_cost hl hd hD hm hf hc (α := h^2/8) (β := 0)
    (fun i v p => by rw [zero_mul,add_zero]; exact hscalar i v p) (by positivity) le_rfl
  simpa only [zero_mul,add_zero] using h

end Hybrid
end RsaFormal.ForceFront.Midpoint
