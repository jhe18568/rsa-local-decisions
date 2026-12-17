import SoftShelteringPoissonRain.Fluctuation.Counts.Tails

/-! # Exact counting decomposition of every half-open square of side n d -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Grid ProbabilityTheory

namespace Counts

def line (n : ℕ) := Finset.Ico (0:ℤ) n

def cells (n : ℕ) := line n ×ˢ line n

def startAt (a d : ℝ) (n : ℕ) := a - n*d/2 + d/2

def origin (z : Point) (d : ℝ) (n : ℕ) : Point := (startAt z.1 d n,startAt z.2 d n)

def countUnit (S : Scene) (T : ℝ≥0∞) (L : ℝ) (z : Point) :=
  variance (N S T L z) storm / L^2

variable {d : ℝ} {n : ℕ}

theorem line_iff (hd : 0 < d) (a x : ℝ) (n : ℕ) :
    position (startAt a d n) d x ∈ line n ↔ x ∈ axis a (n*d) := by
  rw [line,Finset.mem_Ico,position,Int.le_floor,Int.floor_lt,axis,mem_Ico]
  push_cast
  rw [← sub_le_iff_le_add,le_div_iff₀ hd,← lt_sub_iff_add_lt,div_lt_iff₀ hd]
  unfold startAt
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

theorem cells_iff (hd : 0 < d) (z) (n : ℕ) (p) :
    p ∈ poses z (n*d) ↔ p ∈ plane ∧ key (origin z d n) d p ∈ cells n := by
  simp only [Grid.poses,Grid.square,cells,origin,plane,mem_prod,mem_univ,and_true,key,
    Finset.mem_product,line_iff hd]

theorem window_cells (hd : 0 < d) (z) (n : ℕ) :
    (⋃ i : ↥(cells n), cell (origin z d n) d i.val) = poses z (n*d) := by
  ext p
  rw [mem_iUnion,cells_iff hd]
  simp only [key_eq hd]
  exact ⟨fun ⟨i,hp,h⟩ => ⟨hp,h.symm ▸ i.property⟩,
    fun ⟨hp,h⟩ => ⟨⟨_,h⟩,hp,rfl⟩⟩

theorem window_sum (S : Scene) (T) (hd : 0 < d) (z) (n : ℕ) : N S T (n*d) z =ᵐ[storm]
    ∑ i ∈ cells n, N S T d (centre (origin z d n) d i) := by
  let D := fun i : ↥(cells n) => cell (origin z d n) d i.val
  have hD : Pairwise (Function.onFun Disjoint D) := by
    intro i j hn
    exact disjoint_left.mpr fun p hp hq => hn (Subtype.ext
      ((((key_eq hd _ _ _).mp hp).2).symm.trans ((key_eq hd _ _ _).mp hq).2))
  filter_upwards [regular S MeasurableSet.univ] with ω hw
  have hf (i) : (occupants S (D i) T (raw ω)).Finite :=
    (Division.build S (poses_meas _ _) (poses_bounded _ _)).finite hw T
  rw [Finset.sum_apply,← Finset.sum_attach]
  exact number_union D (window_cells hd z n) hD hf

theorem variance_cells (S : Scene) (T) (hd : 0 < d) (z) (n : ℕ) :
    variance (N S T (n*d) z) storm =
      ∑ i ∈ cells n, ∑ j ∈ cells n, cellCov S T d (j-i) := by
  let X := fun i => N S T d (centre (origin z d n) d i)
  have hi (i) (_ : i ∈ cells n) : MemLp (X i) 2 storm :=
    (Division.build S (poses_meas _ _) (poses_bounded _ _)).L2 T
  rw [variance_congr (window_sum S T hd z n),variance_sum' hi]
  simp_rw [X,stationary_counts]

end Counts

end RsaFormal.ForceFront.Fluctuation
