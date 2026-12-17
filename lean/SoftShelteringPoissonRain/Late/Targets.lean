import SoftShelteringPoissonRain.Late.Gamma

/-! # Many regions reading different chronological thinnings of the same rain -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Late
open Window Midpoint

open Local

/-- Label i reads one pose cell on the side retaining proposals in side i.
A side need not contain its cell. In particular it can miss it entirely. -/
structure Targets (S : Scene) (α : Type) where
  cell : α → Set Pose
  side : α → Set Pose
  borel : ∀ i, MeasurableSet (cell i)
  side_meas : ∀ i, MeasurableSet (side i)
  separate : ∀ {i j p}, p ∈ cell i → p ∈ cell j → i = j
  clique : ∀ i, ∀ p ∈ cell i, ∀ q ∈ cell i, S.collide p q

namespace Targets
variable {S : Scene} {α : Type} (L : Targets S α) {u t v : ℝ} {n : ℕ}

def domain (i : α) := (Prod.fst : Drop Pose → Pose) ⁻¹' L.side i

theorem dom_meas (i : α) : MeasurableSet (L.domain i) :=
  (L.side_meas i).preimage measurable_fst

def mark (i : α) (a : Rain) (j : Fin a.1) :=
  j ∈ winners S.window.C (L.domain i) a.2 ∧ (a.2 j).1 ∈ L.cell i

def found (i : α) (t : ℝ) (a : Rain) :=
  ∃ j, L.mark i a j ∧ (a.2 j).2 < t

/-- The pre-t clock in the cell, padded by zero before it rings. -/
def stamp (t : ℝ) (a : Rain) (i : α) :=
  ∑ j, if L.mark i a j ∧ (a.2 j).2 < t then (a.2 j).2 else 0

def legal (i : α) (t : ℝ) (a : Rain) :=
  {p ∈ L.cell i | (p,t) ∈ hole S.window.C (L.domain i) (accepted S.window.C (L.domain i) a)}

def m (i : α) (t : ℝ) (a : Rain) := S.window.μ.real (L.legal i t a)

theorem mark_meas (i : α) (j : Fin n) :
    MeasurableSet {x : Row Pose n | L.mark i ⟨n,x⟩ j} :=
  (winner_meas _ _ (L.dom_meas i) j).inter ((L.borel i).preimage (measurable_pi_apply j).fst)

theorem before_meas (i : α) (j : Fin n) :
    MeasurableSet {z : ℝ × Row Pose n | L.mark i ⟨n,z.2⟩ j ∧ (z.2 j).2 < z.1} :=
  ((L.mark_meas i j).preimage measurable_snd).inter (measurableSet_lt
    ((measurable_pi_apply j).comp measurable_snd).snd measurable_fst)

theorem found_meas (i : α) : MeasurableSet {z : ℝ × Rain | L.found i z.1 z.2} := by
  apply measurable_cloud_sections
  intro n
  exact (Measurable.exists fun j : Fin n => (L.before_meas i j).mem).setOf

theorem stamp_meas : Measurable (fun z : ℝ × Rain => L.stamp z.1 z.2) := by
  intro A hA
  apply measurable_cloud_sections
  intro n
  have he : Measurable (fun z : ℝ × Row Pose n => L.stamp z.1 ⟨n,z.2⟩) := by
    apply Measurable.of_eval
    intro i
    exact Finset.measurable_fun_sum (f := fun j (z : ℝ × Row Pose n) =>
      if L.mark i ⟨n,z.2⟩ j ∧ (z.2 j).2 < z.1 then (z.2 j).2 else 0) Finset.univ fun j _ =>
        Measurable.ite (L.before_meas i j) ((measurable_pi_apply j).comp measurable_snd).snd
          measurable_const
  exact he hA

theorem legal_meas (i : α) :
    MeasurableSet {z : (ℝ × Rain) × Pose | z.2 ∈ L.legal i z.1.1 z.1.2} :=
  ((L.borel i).preimage measurable_snd).inter ((hole_meas S.window.C _ (L.dom_meas i)).preimage
    ((measurable_snd.prodMk measurable_fst.fst).prodMk
      ((measurable_accepted _ _ (L.dom_meas i)).comp measurable_fst.snd)))

theorem m_meas (i : α) : Measurable (fun z : ℝ × Rain => L.m i z.1 z.2) :=
  (measurable_measure_prodMk_left (ν := S.window.μ) (L.legal_meas i)).ennreal_toReal

theorem m_nn (i : α) (t : ℝ) (a : Rain) : 0 ≤ L.m i t a := measureReal_nonneg

theorem m_le (i : α) (t : ℝ) (a : Rain) : L.m i t a ≤ S.window.μ.real (L.cell i) :=
  measureReal_mono fun _ hp => hp.1

theorem legal_iff (i : α) (t : ℝ) (a : Rain) (p : Pose) :
    p ∈ L.legal i t a ↔ p ∈ L.cell i ∧ p ∈ L.side i ∧
      ∀ j ∈ winners S.window.C (L.domain i) a.2, (a.2 j).2 < t → ¬ S.collide p (a.2 j).1 := by
  simp only [legal,mem_ofPred_eq, hole,accepted,
    subrow_all _ a.2 (fun q => S.window.C.hit p q.1 → t ≤ q.2)]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  exact ⟨fun h j hj lt hit => lt.not_ge (h j hj hit),
    fun h j hj hit => le_of_not_gt fun lt => h j hj lt hit⟩

theorem m_anti (i : α) (a : Rain) : Antitone fun t => L.m i t a := by
  intro s t hst
  refine measureReal_mono ?_
  intro p hp
  obtain ⟨hc,hs,h⟩ := (L.legal_iff i t a p).mp hp
  exact (L.legal_iff i s a p).mpr ⟨hc,hs,fun j hj lt => h j hj (lt.trans_le hst)⟩

theorem mark_unique {a : Rain} {j k : Fin a.1} {i : α} (hj : L.mark i a j)
    (hk : L.mark i a k) : (a.2 j).2 = (a.2 k).2 :=
  le_antisymm (le_of_not_gt fun h => ((wins _ _ _ j).mp hj.1).2 _ hk.1 h
    (L.clique i _ hj.2 _ hk.2))
    (le_of_not_gt fun h => ((wins _ _ _ k).mp hk.1).2 _ hj.1 h
      (L.clique i _ hk.2 _ hj.2))

theorem closed {i : α} {a : Rain} (hf : L.found i t a) : L.m i t a = 0 := by
  obtain ⟨j,hj,ht⟩ := hf
  have he : L.legal i t a = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hc,_,h⟩ := (L.legal_iff i t a _).mp hp
    exact h j hj.1 ht (L.clique i _ hc _ hj.2)
  simp [m,he]

theorem stamp_of_mark {a : Rain} (ha : Function.Injective (Prod.snd ∘ a.2))
    {i : α} {j : Fin a.1} (hj : L.mark i a j) (ht : (a.2 j).2 < t) :
    L.stamp t a i = (a.2 j).2 := by
  rw [stamp,Finset.sum_eq_single j,ite_eq_left ⟨hj,ht⟩]
  · exact fun k _ hk => ite_eq_right fun h => hk (ha (L.mark_unique h.1 hj))
  · simp

theorem mark_delete (i : α) (x : Row Pose (n+1)) (k : Fin (n+1))
    (j : Fin n) (ht : (x (k.succAbove j)).2 < (x k).2) :
    L.mark i ⟨_,x⟩ (k.succAbove j) ↔ L.mark i (rest x k) j :=
  and_congr_left' (past_delete_on S.window.C (L.domain i) x k j ht)

theorem found_delete (i : α) (x : Row Pose (n+1)) (k : Fin (n+1)) :
    L.found i (x k).2 ⟨_,x⟩ ↔ L.found i (x k).2 (rest x k) := by
  constructor
  · rintro ⟨j,hj,ht⟩
    have hn : j ≠ k := fun e => ht.ne (congrArg (fun l => (x l).2) e)
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hn
    exact ⟨l,(L.mark_delete i x k l ht).mp hj,ht⟩
  · rintro ⟨l,hl,ht⟩
    exact ⟨_,(L.mark_delete i x k l ht).mpr hl,ht⟩

theorem stamp_delete (x : Row Pose (n+1)) (k : Fin (n+1)) :
    L.stamp (x k).2 ⟨_,x⟩ = L.stamp (x k).2 (rest x k) := by
  funext i
  rw [stamp,stamp,Fin.sum_univ_succAbove _ k]
  simp only [lt_self_iff_false,and_false,ite_false,zero_add]
  apply Finset.sum_congr rfl
  intro j _
  by_cases ht : (x (k.succAbove j)).2 < (x k).2
  · rw [L.mark_delete i x k j ht]
    rfl
  · simp [ht,rest]

theorem m_delete (i : α) (x : Row Pose (n+1)) (k : Fin (n+1)) :
    L.m i (x k).2 ⟨_,x⟩ = L.m i (x k).2 (rest x k) := by
  have he : L.legal i (x k).2 ⟨_,x⟩ = L.legal i (x k).2 (rest x k) := by
    ext p
    rw [legal_iff,legal_iff]
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
    · exact fun h j hj ht => h _ ((past_delete_on _ _ x k j ht).mpr hj) ht
    · intro h j hj ht
      have hn : j ≠ k := fun e => ht.ne (congrArg (fun l => (x l).2) e)
      obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hn
      exact h l ((past_delete_on _ _ x k l ht).mp hj) ht
  rw [m,m,he]

end Targets
end RsaFormal.ForceFront.Late
