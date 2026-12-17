import SoftShelteringPoissonRain.Fluctuation.Counts.Lines

/-! # Exact ordered-pair multiplicity, non-periodic boundaries and the diagonal -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Grid

namespace Counts

def many (n : ℕ) (h : Site) := ((cells n).filter (fun i => h+i ∈ cells n)).card

theorem displacement {n} {i j : Site} (hi : i ∈ cells n) (hj : j ∈ cells n) :
    j-i ∈ Grid.sites n := by
  simp only [cells,Finset.mem_product,line,Finset.mem_Ico,mem_sites,rad,Prod.fst_sub,
    Prod.snd_sub] at hi hj ⊢
  omega

theorem shifted_sum {n} {i : Site} (hi : i ∈ cells n) (f : Site → ℝ) :
    ∑ j ∈ cells n, f (j-i) =
      ∑ h ∈ Grid.sites n, if h+i ∈ cells n then f h else 0 := by
  have he (j : Site) (hj : j ∈ cells n) : f (j-i) =
      ∑ h ∈ Grid.sites n, if h+i = j then f h else 0 := by
    rw [Finset.sum_eq_single_of_mem (j-i) (displacement hi hj)]
    · simp
    · intro h _ hn
      exact ite_eq_right fun hh => hn (eq_sub_iff_add_eq.mpr hh)
  rw [Finset.sum_congr rfl he,Finset.sum_comm]
  exact Finset.sum_congr rfl fun h _ => Finset.sum_ite_eq _ _ _

theorem count_pairs (n : ℕ) (f : Site → ℝ) :
    ∑ i ∈ cells n, ∑ j ∈ cells n, f (j-i) = ∑' h, (many n h:ℝ)*f h := by
  have hz (h) (hh : h ∉ Grid.sites n) : (many n h:ℝ)*f h = 0 := by
    have he : (cells n).filter (fun i => h+i ∈ cells n) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun i hi => hh ?_
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hi
      simpa using displacement h₁ h₂
    simp [many,he]
  rw [tsum_eq_sum hz,Finset.sum_congr rfl (fun i hi => shifted_sum hi f),Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  rfl

theorem line_count (n : ℕ) (h : ℤ) :
    ((line n).filter fun i => h+i ∈ line n).card = n-h.natAbs := by
  have he : (line n).filter (fun i => h+i ∈ line n) =
      Finset.Ico (max 0 (-h)) (min (n:ℤ) (n-h)) := by
    ext x; simp only [line,Finset.mem_filter,Finset.mem_Ico]; omega
  rw [he,Int.card_Ico]
  omega

theorem many_eq (n : ℕ) (h : Site) : many n h = (n-h.1.natAbs)*(n-h.2.natAbs) := by
  have he : (cells n).filter (fun i => h+i ∈ cells n) =
      ((line n).filter fun i => h.1+i ∈ line n) ×ˢ ((line n).filter fun i => h.2+i ∈ line n) := by
    ext; simp only [cells,Finset.mem_filter,Finset.mem_product,Prod.fst_add,Prod.snd_add]; tauto
  rw [many,he,Finset.card_product,line_count,line_count]

theorem diagonal_count (n) : many n 0 = n^2 := by simp [many_eq,sq]

end Counts

end RsaFormal.ForceFront.Fluctuation
