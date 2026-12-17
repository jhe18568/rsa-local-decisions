import SoftShelteringPoissonRain.Local.Endpoints
import SoftShelteringPoissonRain.Front.Queries

/-! # Delete the earliest accepted physical time, including ties in clock values -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Local
open Window

variable {S : Scene}

variable {h : ℝ} (c : Clock S.T h) {n : ℕ} {t u : ℝ}

theorem out_delete (v : Fin (n+1) → Drop Pose) (i : Fin (n+1)) :
    out ⟨n+1,v⟩ = insert (v i).1 (out (rest v i)) := by
  ext p
  rw [out_mem,Finset.mem_insert,out_mem]
  constructor
  · rintro ⟨j,rfl⟩
    rcases eq_or_ne j i with rfl|hj
    · exact Or.inl rfl
    · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
      exact Or.inr ⟨k,rfl⟩
  · rintro (rfl|⟨j,rfl⟩)
    · exact ⟨i,rfl⟩
    · exact ⟨i.succAbove j,rfl⟩

theorem cut_delete (v : Fin (n+1) → Drop Pose) (i : Fin (n+1)) :
    S.window.full.block (timeChange c.slot ⟨n+1,v⟩) =
      (S.window.full.cut ((v i).1,c.slot (v i).2)).block (timeChange c.slot (rest v i)) :=
  block_delete S.window.full (fun j => ((v j).1,c.slot (v j).2)) i

theorem burden_delete (Y : State) (v : Fin (n+1) → Drop Pose) (i : Fin (n+1))
    (ht : ∀ j, (v j).2 ∈ Ioo 0 S.T)
    (hi : ∀ j, (v i).2 ≤ (v j).2) :
    burden S Y (timeChange c.slot ⟨n+1,v⟩) =
      burden S (insert (v i).1 Y) (timeChange c.slot (rest v i)) +
      c.slot (v i).2 * degree S Y (v i).1 := by
  let p := (v i).1
  let f := S.window.full.block (timeChange c.slot ⟨n+1,v⟩)
  let g := S.window.full.block (timeChange c.slot (rest v i))
  have he : free S Y = free S (insert p Y) ∪ removed S Y p := by
    rw [free_add,removed,sdiff_union_inter]
  have hd : Disjoint (free S (insert p Y)) (removed S Y p) := by
    rw [free_add]
    exact disjoint_left.mpr fun _ hx hy => hx.2 hy.2
  have ha : EqOn f.val g.val (free S (insert p Y)) := by
    intro q hq
    rw [free_add] at hq
    dsimp only [f,g]
    rw [cut_delete c v i]
    exact Query.block_congr _ (S.window.full.cut_eq _ hq.2)
  have hb : EqOn f.val (fun _ => c.slot (v i).2) (removed S Y p) := by
    intro q hq
    have hc := c.mem _ (ht i)
    apply le_antisymm
    · have hm := ((S.window.full.le_block (timeChange c.slot ⟨n+1,v⟩) q (f q)).mp le_rfl).2 i hq.2
      exact hm.trans_eq (max_eq_right hc.1)
    · apply (S.window.full.le_block _ q _).mpr
      exact ⟨hc.2, fun j _ => (c.mono (ht i) (ht j) (hi j)).trans (le_max_right _ _)⟩
  change (∫ q in free S Y, f q ∂S.window.μ) =
    (∫ q in free S (insert p Y), g q ∂S.window.μ) + c.slot (v i).2 * degree S Y p
  rw [he,setIntegral_union hd (removed_meas S Y p) f.integrable.integrableOn
    f.integrable.integrableOn, setIntegral_congr_fun (free_meas _ _) ha,
    setIntegral_congr_fun (removed_meas _ _ _) hb,setIntegral_const,smul_eq_mul,mul_comm _ (c.slot _)]
  rfl

/-- The insertion intensity before normalisation reads exactly one pose
and one physical clock. -/
def entry (S : Scene) (σ : ℝ → ℝ) (f : Test) (Y : State) (t u : ℝ) (z : Drop Pose × Rain) :=
  if z.1.1 ∈ free S Y ∧ z.1.2 ∈ Ioc t u then
    ENNReal.ofReal (Real.exp (-σ z.1.2 * degree S Y z.1.1) *
      term S σ f z.1.2 (insert z.1.1 Y) z.2)
  else 0

theorem entry_meas {σ} (hm : Measurable σ) {f : Test} (hf : Reads f) (S : Scene) (Y t u) :
    Measurable (entry S σ f Y t u) := by
  obtain ⟨a,rfl⟩ := cfg_exists Y
  have hp : Measurable (fun z : Drop Pose × Rain => push z.1.1 a) :=
    push_meas.comp (measurable_fst.fst.prodMk (measurable_const (a := a)))
  have hg := (term_joint S hm hf).comp ((measurable_fst.snd.prodMk hp).prodMk measurable_snd)
  simp only [Function.comp_def,cfg_push] at hg
  exact Measurable.ite (((free_meas S _).preimage measurable_fst.fst).inter
    (measurableSet_Ioc.preimage measurable_fst.snd))
    ((((hm.comp measurable_fst.snd).neg.mul
      ((degree_meas S _).comp measurable_fst.fst)).exp.mul hg).ennreal_ofReal) measurable_const

private theorem eligible_first (Y : State) (v : Fin (n+1) → Drop Pose) (i : Fin (n+1))
    (ht : ∀ j, (v j).2 ∈ Ioo 0 S.T) :
    ((v i).1 ∈ free S Y ∧ (v i).2 ∈ Ioc t u ∧
      eligibleAfter S (insert (v i).1 Y) (v i).2 (rest v i)) ↔
    ((v i).2 ≤ u ∧ (∀ j : Fin n, (v i).2 < (v (i.succAbove j)).2) ∧
      eligibleAfter S Y t ⟨n+1,v⟩) := by
  rw [eligibleAfter,eligibleAfter,compatible_delete S.window.C v i,free_add]
  constructor
  · rintro ⟨hp,⟨hlo,hup⟩,hc,hm⟩
    refine ⟨hup,fun j => (hm j).2.1,⟨hc,fun j => (hm j).1.2⟩,?_⟩
    exact (Fin.forall_iff_succAbove i).mpr ⟨⟨hp,hlo,(ht i).2⟩,
      fun j => ⟨(hm j).1.1,hlo.trans (hm j).2.1,(hm j).2.2⟩⟩
  · rintro ⟨hu,hj,⟨hc,hn⟩,hm⟩
    exact ⟨(hm i).1,⟨(hm i).2.1,hu⟩,hc,fun j =>
      ⟨⟨(hm (i.succAbove j)).1,hn j⟩,hj j,(ht _).2⟩⟩

theorem entry_first (f : Test) (Y : State) (t u : ℝ) (v : Fin (n+1) → Drop Pose) (i : Fin (n+1))
    (ht : ∀ j, (v j).2 ∈ Ioo 0 S.T) :
    entry S c.slot f Y t u (v i,rest v i) =
    if (v i).2 ≤ u ∧ ∀ j : Fin n, (v i).2 < (v (i.succAbove j)).2 then
      ENNReal.ofReal (term S c.slot f t Y ⟨n+1,v⟩) else 0 := by
  have he := eligible_first (S := S) (t := t) (u := u) Y v i ht
  have he' :
      ((v i).1 ∈ free S Y ∧ (v i).2 ∈ Ioc t u) ∧
          eligibleAfter S (insert (v i).1 Y) (v i).2 (rest v i) ↔
      ((v i).2 ≤ u ∧ ∀ j : Fin n, (v i).2 < (v (i.succAbove j)).2) ∧
          eligibleAfter S Y t ⟨n+1,v⟩ := by simpa only [and_assoc] using he
  dsimp only [entry,term]
  by_cases hh : ((v i).2 ≤ u ∧ ∀ j : Fin n, (v i).2 < (v (i.succAbove j)).2) ∧
          eligibleAfter S Y t ⟨n+1,v⟩
  · have h := he'.mpr hh
    have hmin : ∀ j, (v i).2 ≤ (v j).2 :=
      (Fin.forall_iff_succAbove i).mpr ⟨le_rfl, fun j => (hh.1.2 j).le⟩
    rw [ite_eq_left h.1,ite_eq_left h.2,ite_eq_left hh.1,ite_eq_left hh.2,
      burden_delete c Y v i ht hmin,out_delete,Finset.union_insert,
      Finset.insert_union,← mul_assoc,← Real.exp_add]
    congr 2
    rw [neg_add_rev,neg_mul]
  · have hneg := mt he'.mp hh
    split_ifs <;> first | solve | simp | tauto

/-- Partition by the minimum *physical* time in the successful table.
Only the time labels, not their rounded values, must be distinct. -/
theorem first_partition (f : Test) (Y : State) (h : t ≤ u) (a : Rain)
    (ht : ∀ i, (a.2 i).2 ∈ Ioo 0 S.T) (hd : Function.Injective (Prod.snd ∘ a.2)) :
    ENNReal.ofReal (term S c.slot f t Y a) = ENNReal.ofReal (term S c.slot f u Y a) +
      deletionSum (fun n z => entry S c.slot f Y t u (z.1,⟨n,z.2⟩)) a := by
  obtain ⟨k,v⟩ := a
  cases k with
  | zero => simp [deletionSum,term,eligibleAfter,inside]
  | succ n =>
    change _ = _ + ∑ i, entry S c.slot f Y t u (v i,rest v i)
    simp_rw [entry_first c f Y t u v _ ht]
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun i => (v i).2)
      Finset.univ_nonempty
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · have hm (j) : (v i).2 < (v (i.succAbove j)).2 :=
        lt_of_le_of_ne (hi _ (Finset.mem_univ _)) fun e => (i.succAbove_ne j) (hd e.symm)
      by_cases hl : (v i).2 ≤ u
      · have hn : ¬ eligibleAfter S Y u ⟨n+1,v⟩ := fun h => hl.not_gt (h.2 i).2.1
        rw [ite_eq_left (And.intro hl hm)]
        simp [term,hn]
      · have he : eligibleAfter S Y u ⟨n+1,v⟩ ↔ eligibleAfter S Y t ⟨n+1,v⟩ := by
          refine ⟨fun H => ⟨H.1,fun j => ⟨(H.2 j).1,h.trans_lt (H.2 j).2.1,(ht j).2⟩⟩,
            fun H => ⟨H.1,fun j => ⟨(H.2 j).1,?_,(ht j).2⟩⟩⟩
          exact (lt_of_not_ge hl).trans_le (hi _ (Finset.mem_univ _))
        simp [hl,he,term]
    · intro j _ hj
      obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hj.symm
      apply ite_eq_right
      intro H
      exact (hi j (Finset.mem_univ _)).not_gt (by simpa [hk] using H.2 k)

end RsaFormal.ForceFront.Local
