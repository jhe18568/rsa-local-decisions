import SoftShelteringPoissonRain.Front.Response

/-! # Delete the spatially rightmost accepted mark, irrespective of its time -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical

namespace RsaFormal.ForceFront.Window

variable {P : Type*} [MeasurableSpace P] {W : Window P}

theorem Query.ext {b c : W.Query} (h : ∀ p, b p = c p) : b = c := by
  cases b; cases c; congr; exact funext h

theorem E_congr {x y : ℝ} (h : x ≤ y) {b c : W.Query}
    (e : ∀ p, x ≤ W.left p → b p = c p) : E x y b = E x y c := by
  rw [E_eq h,E_eq h]
  congr 2
  apply integral_congr_ae
  filter_upwards with p
  split
  · rename_i hp
    exact e p hp.1
  · rfl

/-- A table lying to the left, including the winner at equality,
cannot change the newly charged poses. -/
theorem E_left {x y : ℝ} (h : x ≤ y) (b : W.Query) {a : Record P}
    (ha : ∀ i, W.right (a.2 i).1 ≤ x) : E x y (b.block a) = E x y b :=
  E_congr h fun _ hp => b.block_eq a fun i hit =>
    (W.overlap hit).not_ge ((ha i).trans hp)

theorem exp_charge {x y : ℝ} (h : x ≤ y) (b : W.Query) {a : Record P}
    (ha : ∀ i, W.right (a.2 i).1 ≤ x) :
    ENNReal.ofReal (Real.exp (-charge y (b.block a))) =
      ENNReal.ofReal (E x y b) * ENNReal.ofReal (Real.exp (-charge x (b.block a))) := by
  rw [← E_left h b ha, E, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
  ring_nf

theorem old_branch (g : Mark P) {x y : ℝ} (h : x ≤ y) (b : W.Query) (a : Record P) :
    ENNReal.ofReal (E x y b) * weight g x b a =
      if ∀ i, W.right (a.2 i).1 < x then weight g y b a else 0 := by
  by_cases ha : ∀ i, W.right (a.2 i).1 < x
  · have m : admissible x b a ↔ admissible y b a := by
      unfold admissible inside eligible
      simp only [mem_ofPred_eq,ha,fun i => (ha i).trans_le h]
    rw [ite_eq_left ha, weight, weight, m, exp_charge h b (fun i => (ha i).le)]
    split
    · exact mul_left_comm _ _ _
    · exact mul_zero _
  · have hn : ¬ admissible x b a := fun m => ha fun i => (m.2 i).2.1
    simp [ha,weight,hn]

variable {n : ℕ}

/-- Complementary row of a single distinguished label. -/
def rest (v : Fin (n+1) → Drop P) (i : Fin (n+1)) : Record P :=
  ⟨n,fun k => v (i.succAbove k)⟩

theorem block_delete (b : W.Query) (v : Fin (n+1) → Drop P) (i : Fin (n+1)) :
    b.block ⟨n+1,v⟩ = (b.cut (v i)).block (rest v i) := by
  apply Query.ext
  intro p
  apply eq_of_forall_le_iff
  intro u
  rw [Query.le_block, Query.le_block, Query.le_cut, Fin.forall_iff_succAbove i, and_assoc]
  rfl

theorem marks_delete (g : Mark P) (v : Fin (n+1) → Drop P) (i : Fin (n+1)) :
    marks g ⟨n+1,v⟩ = ENNReal.ofReal (g (v i)) * marks g (rest v i) :=
  Fin.prod_univ_succAbove (fun j => ENNReal.ofReal (g (v j))) i

theorem compatible_delete (C : Collision P) (v : Fin (n+1) → Drop P) (i : Fin (n+1)) :
    compatible C ⟨n+1,v⟩ ↔ compatible C (rest v i) ∧
      ∀ j, ¬ C.hit ((rest v i).2 j).1 (v i).1 := by
  constructor
  · intro h
    exact ⟨fun j k ne => h _ _ (fun e => ne (Fin.succAbove_right_injective e)),
      fun j => h _ i (i.succAbove_ne j)⟩
  · rintro ⟨h,h'⟩ j k ne hit
    rcases eq_or_ne j i with rfl|hj
    · obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq ne.symm
      exact h' l (C.symm hit)
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
    rcases eq_or_ne k i with rfl|hk
    · exact h' l hit
    obtain ⟨m,rfl⟩ := Fin.exists_succAbove_eq hk
    exact h l m (fun e => ne (congrArg _ e)) hit

theorem admit_delete {y : ℝ} (b : W.Query) (v : Fin (n+1) → Drop P) (i : Fin (n+1))
    (hi : ∀ j, W.right ((rest v i).2 j).1 < W.right (v i).1) :
    admissible y b ⟨n+1,v⟩ ↔ v i ∈ eligible y b ∧
      admissible (W.right (v i).1) (b.cut (v i)) (rest v i) := by
  rw [admissible,compatible_delete]
  constructor
  · rintro ⟨⟨hc,hn⟩,he⟩
    refine ⟨he i,hc,fun j => ⟨(he (i.succAbove j)).1,hi j,?_⟩⟩
    exact (b.cut_full (he i).1 _).mpr ⟨(he (i.succAbove j)).2.2,hn j⟩
  · rintro ⟨hq,hc,he⟩
    have m (j) := (b.cut_full hq.1 _).mp (he j).2.2
    refine ⟨⟨hc,fun j => (m j).2⟩,?_⟩
    exact (Fin.forall_iff_succAbove i).mpr ⟨hq,fun j =>
      ⟨(he j).1,(hi j).trans hq.2.1,(m j).1⟩⟩

/-- The factor which will be integrated by the reduced one-point Mecke formula. -/
def branch (g : Mark P) (x y : ℝ) (b : W.Query) (z : Drop P × Record P) : ℝ≥0∞ :=
  if x ≤ W.right z.1.1 ∧ z.1 ∈ eligible y b then
    ENNReal.ofReal (E (W.right z.1.1) y b) * (ENNReal.ofReal (g z.1) *
      weight g (W.right z.1.1) (b.cut z.1) z.2)
  else 0

theorem E_meas (y : ℝ) (b : W.Query) : Measurable (fun r => E r y b) :=
  ((charge_meas (W := W) (x := id) measurable_id (b := fun _ => b)
    (b.meas.comp measurable_snd)).sub measurable_const).exp

theorem branch_meas (g : Mark P) (x y : ℝ) (b : W.Query) : Measurable (branch g x y b) := by
  refine Measurable.ite ((measurableSet_le measurable_const
    (W.mr.comp measurable_fst.fst)).inter ((eligible_meas y b).preimage measurable_fst))
    (((E_meas y b).comp (W.mr.comp measurable_fst.fst)).ennreal_ofReal.mul
      ((g.meas.comp measurable_fst).ennreal_ofReal.mul ?_)) measurable_const
  exact weight_meas g (x := fun q : Drop P => W.right q.1) (W.mr.comp measurable_fst)
    (b := b.cut) b.cut_meas

theorem branch_top (g : Mark P) (x y : ℝ) (b : W.Query)
    (v : Fin (n+1) → Drop P) (i : Fin (n+1)) :
    branch g x y b (v i,rest v i) =
      if x ≤ W.right (v i).1 ∧ (∀ j, W.right ((rest v i).2 j).1 < W.right (v i).1) then
        weight g y b ⟨n+1,v⟩ else 0 := by
  unfold branch
  by_cases hx : x ≤ W.right (v i).1
  · by_cases hm : ∀ j, W.right ((rest v i).2 j).1 < W.right (v i).1
    · rw [ite_eq_left (And.intro hx hm), weight, weight, admit_delete b v i hm]
      by_cases he : v i ∈ eligible y b
      · have hle : ∀ j, W.right ((⟨n+1,v⟩ : Record P).2 j).1 ≤ W.right (v i).1 :=
          (Fin.forall_iff_succAbove i).mpr ⟨le_rfl,fun j => (hm j).le⟩
        rw [exp_charge he.2.1.le b hle, block_delete, marks_delete]
        simp only [hx, he, true_and, ↓reduceIte]
        split
        · ac_rfl
        · simp
      · simp [he]
    · have hn : ¬ admissible (W.right (v i).1) (b.cut (v i)) (rest v i) :=
        fun h => hm fun j => (h.2 j).2.1
      simp [weight,hm,hn]
  · simp [hx]

/-- Pathwise classification of a table. The selected index maximizes the
right endpoint; its arrival time is not compared with the other times. -/
theorem rightmost (g : Mark P) {x y : ℝ} (h : x ≤ y) (b : W.Query) (a : Record P)
    (hd : Function.Injective ((fun q : Drop P => W.right q.1) ∘ a.2)) :
    weight g y b a = ENNReal.ofReal (E x y b) * weight g x b a +
      deletionSum (fun n z => branch g x y b (z.1,⟨n,z.2⟩)) a := by
  rw [old_branch g h b a]
  obtain ⟨n,v⟩ := a
  cases n with
  | zero => simp [deletionSum]
  | succ n =>
    change _ = _ + ∑ i : Fin (n+1), branch g x y b (v i,rest v i)
    simp_rw [branch_top]
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => W.right (v i).1)
      Finset.univ_nonempty
    rw [Finset.sum_eq_single i]
    · have hm (j) : W.right ((rest v i).2 j).1 < W.right (v i).1 :=
        lt_of_le_of_ne (hi _ (Finset.mem_univ _)) (fun e => (i.succAbove_ne j) (hd e))
      by_cases hx : W.right (v i).1 < x
      · have h' (j) := (hi j (Finset.mem_univ _)).trans_lt hx
        simp [h',hx.not_ge]
      · have h' : ¬ ∀ j, W.right (v j).1 < x := fun h => hx (h i)
        simp [h',hm,le_of_not_gt hx]
    · intro j _ ne
      obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq ne.symm
      apply ite_eq_right
      intro H
      apply (hi j (Finset.mem_univ _)).not_gt
      rw [← hk]
      exact H.2 k
    · simp

theorem measurable_weight (g : Mark P) (x : ℝ) (b : W.Query) : Measurable (weight g x b) :=
  (weight_meas g (x := fun _ : Unit => x) measurable_const (b := fun _ => b)
    (b.meas.comp measurable_snd)).comp (measurable_prodMk_left (x := ()))

variable [Inhabited P]

theorem spatial_mecke (g : Mark P) {x y : ℝ} (h : x ≤ y) (b : W.Query)
    (h0 : ∀ u, W.μ (W.right ⁻¹' {u}) = 0) :
    responseN g y b = ENNReal.ofReal (E x y b) * responseN g x b +
      ∫⁻ q, if x ≤ W.right q.1 ∧ q ∈ eligible y b then
        ENNReal.ofReal (E (W.right q.1) y b) * (ENNReal.ofReal (g q) *
          responseN g (W.right q.1) (b.cut q)) else 0 ∂W.spacetime := by
  have hd : ∀ᵐ a ∂tables W.spacetime,
      Function.Injective ((fun q : Drop P => W.right q.1) ∘ a.2) := by
    apply tables_distinct _ (W.mr.comp measurable_fst)
    intro u
    have e : ((W.right ∘ Prod.fst) ⁻¹' {u} : Set (Drop P)) =
        (W.right ⁻¹' {u}) ×ˢ univ := by ext; simp
    rw [e,spacetime,Measure.prod_prod,h0,zero_mul]
  have he := hd.mono fun a ha => rightmost g h b a ha
  rw [response_tables, lintegral_congr_ae he,
    lintegral_add_left (f := fun a => ENNReal.ofReal (E x y b) * weight g x b a)
      (measurable_const.mul (measurable_weight g x b)),
    lintegral_const_mul _ (measurable_weight g x b), ← response_tables,
    tables_mecke _ (branch_meas g x y b)]
  congr 1
  apply lintegral_congr
  intro q
  by_cases hq : x ≤ W.right q.1 ∧ q ∈ eligible y b
  · simp only [branch,hq,true_and,↓reduceIte, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      response_tables]
  · simp [branch,hq]

end RsaFormal.ForceFront.Window
