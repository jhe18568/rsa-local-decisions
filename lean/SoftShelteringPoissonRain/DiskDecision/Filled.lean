import SoftShelteringPoissonRain.DiskDecision.LateRank

/-! # A rational five-label obstruction to extending the empty-circle hypothesis -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

namespace Filled

/-- Labels 0,1,2 define the empty circle. Label 3 is the fill, 4 the
later designated label. The limiting triangle need not be equilateral. -/
def sites : Table (Fin 5) := ![(1,0),(-3/5,4/5),(-3/5,-4/5),(0,0),(4,0)]

def fractions : Fin 5 → ℝ := ![3/8,5/16,5/16,0,0]

def spokes : Edges (Fin 5) := {(0,3),(1,3),(2,3)}

theorem spaced : Spaced sites := by
  intro i j h
  rw [← sq_le_sq₀ zero_le_one (euclid_nn _ _),euclid_sq]
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | norm_num [sites]

theorem radial : Radial sites 0 fractions := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i; fin_cases i <;> norm_num [fractions]
  · norm_num [fractions,Fin.sum_univ_succ]
  · intro i hi
    rw [← sq_eq_sq₀ (euclid_nn _ _) zero_le_one,euclid_sq]
    fin_cases i <;> simp [fractions,sites] at hi ⊢ <;> norm_num
  · ext <;> norm_num [sites,fractions,Fin.sum_univ_succ]

theorem contacts : Contact sites spokes := by
  refine ⟨spaced.injective,?_,?_⟩
  · intro e he
    simp only [spokes,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl <;> decide
  · intro e he
    rw [← sq_eq_sq₀ (euclid_nn _ _) zero_le_one,euclid_sq]
    simp only [spokes,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl <;> norm_num [sites]

theorem filled_row : radiusRow sites 0 fractions ∈ Submodule.span ℝ (rows sites spokes) := by
  have hm (i : Fin 5) (h : (i,3) ∈ spokes) :
      fractions i • edge sites (i,3) ∈ Submodule.span ℝ (rows sites spokes) :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,h,rfl⟩)
  have he : radiusRow sites 0 fractions =
      fractions 0 • edge sites (0,3) + fractions 1 • edge sites (1,3) +
      fractions 2 • edge sites (2,3) := by
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,radiusRow,
      edge_eval _ (by decide : (0:Fin 5) ≠ 3),
      edge_eval _ (by decide : (1:Fin 5) ≠ 3),
      edge_eval _ (by decide : (2:Fin 5) ≠ 3)]
    fin_cases i <;> ext <;> norm_num [sites,fractions]
  rw [he]
  exact add_mem (add_mem (hm 0 (by simp [spokes])) (hm 1 (by simp [spokes])))
    (hm 2 (by simp [spokes]))

theorem rank_drop :
    Spaced sites ∧ Radial sites 0 fractions ∧ Contact sites spokes ∧
    (∀ i : Fin 5, i < 3 → 1 ≤ euclid 0 (sites i)) ∧
    euclid 0 (sites 4) = 4 ∧ weight spokes = 2 ∧
    rowRank (insert (radiusRow sites 0 fractions) (rows sites spokes)) = 3 := by
  have hh : heads spokes = {3} := by simp [heads,spokes]
  refine ⟨spaced,radial,contacts,?_,?_,?_,?_⟩
  · intro i hi
    exact (radial.unit i (by fin_cases i <;> simp [fractions] at hi ⊢)).ge
  · rw [← sq_eq_sq₀ (euclid_nn _ _) (by norm_num),euclid_sq]
    norm_num [sites]
  · have hc : incoming spokes 3 = {0,1,2} := by
      ext i
      simp [spokes]
    rw [weight,hh,Finset.sum_singleton,hc]
    decide
  · rw [rowRank,Submodule.span_insert_eq_span filled_row]
    exact (star_rank contacts (by rw [hh]; simp)).trans (by decide)

end Filled

end RsaFormal.ForceFront.DiskDecision
