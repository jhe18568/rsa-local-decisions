import SoftShelteringPoissonRain.DiskDecision.Marks

/-! # Measurable sums over the distinct geometric objects certified by finite tuples -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {n m : ℕ} {α : Type}

abbrev Rule (n : ℕ) := RowT n → Sky → Prop

/-- A key can be a tuple of actual labels, a circumcenter, or a pair of
circumcenters. Different witnesses of a given key are counted only once. -/
def keys (R : Rule n) (f : RowT n → α) (X : Sky) : Set α :=
  f '' {q | range q ⊆ X ∧ R q X}

def tally (R : Rule n) (f : RowT n → α) (g : α → ℝ≥0∞) (X : Sky) :=
  ∑' a : ↥(keys R f X), g a.val

variable {R : Rule n} {f : RowT n → α} {g : α → ℝ≥0∞} {X : Sky} {b : ℝ≥0∞}

theorem tally_indicator (R : Rule n) (f : RowT n → α) (g : α → ℝ≥0∞) (X) :
    tally R f g X = ∑' a, (keys R f X).indicator g a :=
  tsum_subtype _ _

theorem lt_tally :
    b < tally R f g X ↔ ∃ m, ∃ q : Fin m → RowT n,
      (∀ i, range (q i) ⊆ X ∧ R (q i) X) ∧ Function.Injective (f ∘ q) ∧
        b < ∑ i, g (f (q i)) := by
  constructor
  · rw [tally,ENNReal.tsum_eq_iSup_sum,lt_iSup_iff]
    rintro ⟨s,hs⟩
    let a (i : Fin s.card) := (s.equivFin.symm i).val
    have he (i) : ∃ q, (range q ⊆ X ∧ R q X) ∧ f q = (a i).val := (a i).2
    choose q hq hf using he
    refine ⟨s.card,q,hq,?_,?_⟩
    · intro i j h
      change f (q i) = f (q j) at h
      rw [hf,hf] at h
      exact s.equivFin.symm.injective (Subtype.ext (Subtype.ext h))
    · simp_rw [hf]
      have hh := s.equivFin.symm.sum_comp (fun y : ↥s => g y.val.val)
      rw [Finset.univ_eq_attach,Finset.sum_attach s (fun a => g a.val)] at hh
      exact hs.trans_eq hh.symm
  · rintro ⟨k,q,hq,hi,hg⟩
    let e : Fin k ↪ ↥(keys R f X) :=
      ⟨fun i => ⟨f (q i),q i,hq i,rfl⟩,fun _ _ he => hi (congrArg Subtype.val he)⟩
    refine hg.trans_le (le_trans ?_ (ENNReal.sum_le_tsum (Finset.univ.map e)))
    rw [Finset.sum_map]
    exact le_rfl

theorem tally_mono {U : Rule n} {h : α → ℝ≥0∞}
    (hu : ∀ q, range q ⊆ X → R q X → U q X)
    (hg : ∀ q, range q ⊆ X → R q X → g (f q) ≤ h (f q)) :
    tally R f g X ≤ tally U f h X := by
  rw [tally_indicator,tally_indicator]
  apply ENNReal.tsum_le_tsum
  intro a
  by_cases ha : a ∈ keys R f X
  · obtain ⟨q,⟨hq,hr⟩,rfl⟩ := ha
    rw [indicator_of_mem (show f q ∈ keys R f X from ⟨q,⟨hq,hr⟩,rfl⟩),
      indicator_of_mem (show f q ∈ keys U f X from ⟨q,⟨hq,hu _ hq hr⟩,rfl⟩)]
    exact hg _ hq hr
  · rw [indicator_of_notMem ha]; exact bot_le

def rowsOf (q : RowT (m*n)) (i : Fin m) : RowT n :=
  fun j => q (finProdFinEquiv (i,j))

theorem rows_iff {P : (Fin m → RowT n) → Prop} :
    (∃ q : Fin m → RowT n, (∀ i, range (q i) ⊆ X) ∧ P q) ↔
      ∃ a : RowT (m*n), range a ⊆ X ∧ P (rowsOf a) := by
  constructor
  · rintro ⟨q,hq,h⟩
    let a (k : Fin (m*n)) := Function.uncurry q (finProdFinEquiv.symm k)
    have he : rowsOf a = q := by
      funext i j
      simp only [rowsOf,a,Equiv.symm_apply_apply,Function.uncurry_apply_pair]
    exact ⟨a,range_subset_iff.mpr fun k => hq _ (mem_range_self _),he.symm ▸ h⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨_,fun _ => range_subset_iff.mpr fun _ => ha (mem_range_self _),h⟩

theorem rows_meas (i : Fin m) : Measurable (fun q : RowT (m*n) => rowsOf q i) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem tally_rows :
    b < tally R f g X ↔ ∃ m, ∃ a : RowT (m*n), range a ⊆ X ∧
      (∀ i, R (rowsOf a i) X) ∧ Function.Injective (f ∘ rowsOf a) ∧
        b < ∑ i, g (f (rowsOf a i)) := by
  rw [lt_tally]
  apply exists_congr
  intro m
  rw [← rows_iff (P := fun q : Fin m → RowT n =>
    (∀ i, R (q i) X) ∧ Function.Injective (f ∘ q) ∧ b < ∑ i, g (f (q i)))]
  simp only [forall_and,and_assoc]

def Rule.Borel (R : Rule n) :=
  Measurable (fun u : RowT n × Sample => R u.1 (raw u.2))

theorem tally_meas [MeasurableSpace α] [MeasurableEq α] (hr : R.Borel) (hf : Measurable f)
    (hg : Measurable g) : Measurable (fun ω => tally R f g (raw ω)) := by
  apply measurable_of_Ioi
  intro b
  simp only [preimage,Ioi,mem_ofPred_eq,tally_rows]
  refine (Measurable.exists fun m => Positive.exists_row (n := m*n)
    (P := fun a Y => (∀ i, R (rowsOf a i) Y) ∧ Function.Injective (f ∘ rowsOf a) ∧
      b < ∑ i, g (f (rowsOf a i))) ?_).setOf
  have hq (i : Fin m) : Measurable (fun u : RowT (m*n) × Sample => rowsOf u.1 i) :=
    (rows_meas i).comp measurable_fst
  have he (i) := hf.comp (hq i)
  refine (Measurable.forall fun i => Measurable.comp hr
    ((hq i).prodMk measurable_snd)).and (Measurable.and ?_ ?_)
  · have hi : Measurable (fun u : RowT (m*n) × Sample =>
        ∀ i j : Fin m, f (rowsOf u.1 i) = f (rowsOf u.1 j) → i = j) :=
      Measurable.forall fun i => Measurable.forall fun j =>
        Measurable.imp (measurableSet_eq_fun (he i) (he j)).mem measurable_const
    exact hi
  · exact (measurableSet_lt measurable_const
      (Finset.univ.measurable_fun_sum fun i _ => hg.comp (he i))).mem

end RsaFormal.ForceFront.DiskDecision
