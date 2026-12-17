import SoftShelteringPoissonRain.Front.Rightmost

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical

namespace RsaFormal.ForceFront.Window

variable {P : Type*} [MeasurableSpace P] {W : Window P}

variable {n : ℕ}

def retainedIndices (W : Window P) (x : ℝ) (v : Fin n → Drop P) :=
  Finset.univ.filter fun i => x ≤ W.right (v i).1

/-- Keep the crossing and right part, including equality at the right support. -/
def retain (W : Window P) (x : ℝ) (a : Record P) :=
  subrow (W.retainedIndices x a.2) a.2

theorem retain_meas (W : Window P) (x : ℝ) : Measurable (W.retain x) := by
  apply measurable_on_layers
  intro k
  have hw (s : Finset (Fin k)) :
      MeasurableSet {v : Fin k → Drop P | W.retainedIndices x v = s} := by
    simp only [retainedIndices, Finset.ext_iff,Finset.mem_filter,Finset.mem_univ,true_and]
    exact (Measurable.forall fun i => Measurable.iff
      (measurableSet_le measurable_const (W.mr.comp (measurable_pi_apply i).fst)).mem
      measurable_const).setOf
  intro S hS
  have he : (fun v => W.retain x ⟨k,v⟩) ⁻¹' S =
      ⋃ s, {v | W.retainedIndices x v = s} ∩ subrow s ⁻¹' S := by
    ext v
    simp [retain]
  rw [he]
  exact MeasurableSet.iUnion fun s => (hw s).inter (measurable_subrow s hS)

theorem compatible_split (C : Collision P) (v : Fin n → Drop P) (s : Finset (Fin n)) :
    compatible C ⟨n,v⟩ ↔ compatible C (subrow s v) ∧ compatible C (subrow sᶜ v) ∧
      ∀ i, ∀ j, ¬ C.hit ((subrow sᶜ v).2 i).1 ((subrow s v).2 j).1 := by
  have he : (∀ i, ∀ j, ¬ C.hit ((subrow sᶜ v).2 i).1 ((subrow s v).2 j).1) ↔
      ∀ i ∈ sᶜ, ∀ j ∈ s, ¬ C.hit (v i).1 (v j).1 := by
    rw [subrow_all sᶜ v (fun q => ∀ j, ¬ C.hit q.1 ((subrow s v).2 j).1)]
    exact forall_congr' fun i => forall_congr' fun _ =>
      subrow_all s v (fun q => ¬ C.hit (v i).1 q.1)
  rw [row_compatible,row_compatible,he]
  simp only [Finset.mem_compl]
  constructor
  · intro h
    exact ⟨fun i _ j _ => h i j, fun i _ j _ => h i j,
      fun i hi j hj => h i j (by rintro rfl; exact hi hj)⟩
  · rintro ⟨ha,hb,hc⟩ i j hij hit
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
    · exact ha i hi j hj hij hit
    · exact hc j hj i hi (C.symm hit)
    · exact hc i hi j hj hit
    · exact hb i hi j hj hij hit

theorem marks_split (g : Mark P) (v : Fin n → Drop P) (s : Finset (Fin n)) :
    marks g ⟨n,v⟩ = marks g (subrow s v) * marks g (subrow sᶜ v) := by
  unfold marks
  rw [subrow_prod s v (fun q => ENNReal.ofReal (g q)),
    subrow_prod sᶜ v (fun q => ENNReal.ofReal (g q)), Finset.prod_mul_prod_compl]

theorem block_split (b : W.Query) (v : Fin n → Drop P) (s : Finset (Fin n)) :
    b.block ⟨n,v⟩ = (b.block (subrow s v)).block (subrow sᶜ v) := by
  apply Query.ext
  intro p
  apply eq_of_forall_le_iff
  intro t
  rw [Query.le_block,Query.le_block,Query.le_block,
    subrow_all s v (fun q => W.C.hit p q.1 → t ≤ max 0 q.2),
    subrow_all sᶜ v (fun q => W.C.hit p q.1 → t ≤ max 0 q.2), and_assoc]
  refine and_congr_right fun _ => ⟨fun h => ⟨fun i _ => h i,fun i _ => h i⟩,?_⟩
  exact fun h i => if hi : i ∈ s then h.1 i hi else h.2 i (Finset.mem_compl.mpr hi)

/-- U is the newly eligible right-end strip, with the mark times integrated
only here. V (the activation strip) occurs separately in E. -/
def layerOK (x y : ℝ) (b : W.Query) (a : Record P) :=
  compatible W.C a ∧ inside {q | x ≤ W.right q.1 ∧ q ∈ eligible y b} a

def toll (g : Mark P) (x y : ℝ) (b : W.Query) (a : Record P) :=
  if layerOK x y b a then marks g a * ENNReal.ofReal (E x y (b.block a)) else 0

theorem block_param (b : W.Query) : Measurable (fun z : Record P × P => b.block z.1 z.2) :=
  Query.block_meas (b := fun _ : Record P => b) (b.meas.comp measurable_snd) (a := id) measurable_id

theorem layerOK_meas (x y : ℝ) (b : W.Query) : MeasurableSet {a | layerOK x y b a} :=
  (compatible_meas W.C).inter (inside_meas _ ((measurableSet_le measurable_const
    (W.mr.comp measurable_fst)).inter (eligible_meas y b)))

theorem toll_meas (g : Mark P) (x y : ℝ) (b : W.Query) : Measurable (toll g x y b) := by
  have hc (r : ℝ) : Measurable (fun a => charge r (b.block a)) :=
    charge_meas (x := fun _ => r) measurable_const (b := b.block) (block_param b)
  exact Measurable.ite (layerOK_meas x y b)
    ((marks_meas g).mul ((hc x).sub (hc y)).exp.ennreal_ofReal) measurable_const

theorem split_admissible {x y : ℝ} (h : x ≤ y) (b : W.Query) (v : Fin n → Drop P)
    (s : Finset (Fin n)) :
    layerOK x y b (subrow s v) ∧ admissible x (b.block (subrow s v)) (subrow sᶜ v) ↔
      s = W.retainedIndices x v ∧ admissible y b ⟨n,v⟩ := by
  have hs : s = W.retainedIndices x v ↔ ∀ i, i ∈ s ↔ x ≤ W.right (v i).1 := by
    simp [retainedIndices, Finset.ext_iff]
  rw [hs,admissible,admissible,compatible_split W.C v s]
  constructor
  · rintro ⟨⟨hp,ht⟩,hc,he⟩
    have hm (j) := (b.block_full (a := subrow s v) (fun i => (ht i).2.1) _).mp (he j).2.2
    have hu := (subrow_all s v (fun q => x ≤ W.right q.1 ∧ q ∈ eligible y b)).mp ht
    have hl := (subrow_all sᶜ v (fun q => W.right q.1 < x ∧ q ∈ eligible y b)).mp
      (fun i => ⟨(he i).2.1,(he i).1,(he i).2.1.trans_le h,(hm i).1⟩)
    refine ⟨fun i => ⟨fun hi => (hu i hi).1,fun hi => by
      by_contra hn
      exact (hl i (Finset.mem_compl.mpr hn)).1.not_ge hi⟩,
      ⟨hp,hc,fun j => (hm j).2⟩,fun i => ?_⟩
    by_cases hi : i ∈ s
    · exact (hu i hi).2
    · exact (hl i (Finset.mem_compl.mpr hi)).2
  · rintro ⟨hs',⟨hp,hc,hn⟩,he⟩
    have ht : inside {q | x ≤ W.right q.1 ∧ q ∈ eligible y b} (subrow s v) :=
      (subrow_all s v (fun q => x ≤ W.right q.1 ∧ q ∈ eligible y b)).mpr
        fun i hi => ⟨(hs' i).mp hi,he i⟩
    refine ⟨⟨hp,ht⟩,hc,fun i => ?_⟩
    have hi := row_mem sᶜ i
    have hq := he (sᶜ.orderEmbOfFin rfl i)
    exact ⟨hq.1,lt_of_not_ge (fun m => Finset.mem_compl.mp hi ((hs' _).mpr m)),
      (b.block_full (a := subrow s v) (fun j => (ht j).2.1) _).mpr ⟨hq.2.2,hn i⟩⟩

theorem split_weight (g : Mark P) {x y : ℝ} (h : x ≤ y) (b : W.Query)
    (v : Fin n → Drop P) (s : Finset (Fin n)) :
    toll g x y b (subrow s v) * weight g x (b.block (subrow s v)) (subrow sᶜ v) =
      if s = W.retainedIndices x v then weight g y b ⟨n,v⟩ else 0 := by
  have he := split_admissible h b v s
  by_cases hh : layerOK x y b (subrow s v) ∧ admissible x (b.block (subrow s v)) (subrow sᶜ v)
  · obtain ⟨hs,hg⟩ := he.mp hh
    rw [toll,weight,ite_eq_left hh.1,ite_eq_left hh.2,ite_eq_left hs,weight,ite_eq_left hg,
      block_split b v s,marks_split g v s,
      exp_charge h (b.block (subrow s v)) (a := subrow sᶜ v) (fun i => (hh.2.2 i).2.1.le)]
    ac_rfl
  · have hz : (if s = W.retainedIndices x v then weight g y b ⟨n,v⟩ else 0) = 0 := by
      split
      · rename_i hs
        exact ite_eq_right fun ha => hh (he.mpr ⟨hs,ha⟩)
      · rfl
    rw [hz,toll,weight]
    split_ifs <;> simp_all

variable [Inhabited P]

/-- Weighted law of the part retained at x from a successful experiment
at y, tested against an arbitrary nonnegative measurable statistic. -/
theorem thick_test (g : Mark P) {x y : ℝ} (h : x ≤ y) (b : W.Query)
    {F : Record P → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ a, F (W.retain x a) * weight g y b a ∂tables W.spacetime) =
      ∫⁻ p, F p * (toll g x y b p * responseN g x (b.block p)) ∂tables W.spacetime := by
  let f (z : Record P × Record P) :=
    F z.1 * (toll g x y b z.1 * weight g x (b.block z.1) z.2)
  have hm : Measurable f := (hF.comp measurable_fst).mul
    (((toll_meas g x y b).comp measurable_fst).mul
      (weight_meas g (x := fun _ => x) measurable_const (b := b.block) (block_param b)))
  have he (a : Record P) :
      F (W.retain x a) * weight g y b a =
        ∑ s : Finset (Fin a.1), f (subrow s a.2,subrow sᶜ a.2) := by
    obtain ⟨n,v⟩ := a
    simp [f,split_weight g h b,mul_ite,retain]
  simp_rw [he]
  rw [tables_split _ hm]
  apply lintegral_congr
  intro p
  rw [response_tables, ← lintegral_const_mul _ (measurable_weight g x (b.block p)),
    ← lintegral_const_mul _ (show Measurable (fun a => toll g x y b p * weight g x (b.block p) a)
      from measurable_const.mul (measurable_weight g x (b.block p)))]

theorem thick_layer (g : Mark P) {x y : ℝ} (h : x ≤ y) (b : W.Query) :
    responseN g y b =
      ∫⁻ p, toll g x y b p * responseN g x (b.block p) ∂tables W.spacetime := by
  simpa only [one_mul, response_tables] using
    thick_test g h b (F := fun _ => 1) measurable_const

end RsaFormal.ForceFront.Window
