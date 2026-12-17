import SoftShelteringPoissonRain.Fluctuation.Lattice.Cells

/-! # Cell assignment and neighbourhoods without boundary exceptions -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Grid

def position (a d x : ℝ) := ⌊(x-a)/d+1/2⌋

def key (z : Point) (d : ℝ) (p : Pose) : Site :=
  (position z.1 d p.2.1,position z.2 d p.2.2)

variable {i j k : Site} {n : ℕ} {d : ℝ} {z : Point} {p q : Pose} {a x y : ℝ}

theorem index_eq (hd : 0 < d) (a x : ℝ) (i : ℤ) :
    position a d x = i ↔ x ∈ axis (a+i*d) d := by
  rw [position,Int.floor_eq_iff,axis,mem_Ico,← sub_le_iff_le_add,le_div_iff₀ hd,
    ← lt_sub_iff_add_lt,div_lt_iff₀ hd]
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

theorem key_eq (hd : 0 < d) (z : Point) (p : Pose) (i) :
    p ∈ cell z d i ↔ p ∈ plane ∧ key z d p = i := by
  rcases i with ⟨i,j⟩
  simp only [plane,cell,centre,poses,square,mem_prod,mem_univ,and_true,key,Prod.mk.injEq]
  exact and_congr_right fun _ => (and_congr (index_eq hd _ _ _) (index_eq hd _ _ _)).symm

theorem key_mem (hd : 0 < d) (z) (hp : p ∈ plane) : p ∈ cell z d (key z d p) :=
  (key_eq hd _ _ _).mpr ⟨hp,rfl⟩

theorem axis_block (hd : 0 < d) {i j : ℤ} (hx : x ∈ axis (a+i*d) d) (n : ℕ) :
    x ∈ axis (a+j*d) (width d n) ↔ (i-j).natAbs ≤ n := by
  rw [axis,mem_Ico,width]
  change a+i*d-d/2 ≤ x ∧ x < a+i*d+d/2 at hx
  constructor
  · intro h
    by_contra hn
    rcases show i+1 ≤ j-(n:ℤ) ∨ j+(n:ℤ)+1 ≤ i by omega with he|he
    · have ht : (i:ℝ)+1 ≤ j-(n:ℝ) := by exact_mod_cast he
      linarith only [h.1,hx.2,mul_le_mul_of_nonneg_right ht hd.le]
    · have ht : (j:ℝ)+n+1 ≤ i := by exact_mod_cast he
      linarith only [h.2,hx.1,mul_le_mul_of_nonneg_right ht hd.le]
  · intro h
    have hl : (j:ℝ)-n ≤ i := by exact_mod_cast (show j-(n:ℤ) ≤ i by omega)
    have hr : (i:ℝ) ≤ j+n := by exact_mod_cast (show i ≤ j+(n:ℤ) by omega)
    constructor
    · linarith only [hx.1,mul_le_mul_of_nonneg_right hl hd.le]
    · linarith only [hx.2,mul_le_mul_of_nonneg_right hr hd.le]

theorem patch_key (hd : 0 < d) (z i n) (p : Pose) :
    p ∈ patch (centre z d i) d n ↔ p ∈ plane ∧ rad (key z d p - i) ≤ n := by
  have h (a x) := (index_eq hd a x _).mp rfl
  simp only [patch,centre,poses,square,mem_prod,plane,mem_univ,and_true,rad,
    Prod.fst_sub,Prod.snd_sub,max_le_iff,key]
  exact and_congr_right fun _ => and_congr (axis_block hd (h _ _) n) (axis_block hd (h _ _) n)

theorem root_key (hd : 0 < d) (z n) (p : Pose) :
    p ∈ patch z d n ↔ p ∈ plane ∧ rad (key z d p) ≤ n := by
  simpa using patch_key hd z 0 n p

theorem axis_distance (hd : 0 < d) (a : ℝ) (he : |x-y| ≤ d) :
    (position a d x - position a d y).natAbs ≤ 1 := by
  apply (axis_block hd (j := position a d y) ((index_eq hd a x _).mp rfl) 1).mp
  have hy := (index_eq hd a y _).mp rfl
  simp only [width,Nat.cast_one,axis,mem_Ico] at hy ⊢
  constructor <;> linarith [abs_le.mp he]

theorem neighbours (hd : 0 < d) (z : Point) (he : dist p.2 q.2 ≤ d) :
    rad (key z d p - key z d q) ≤ 1 := by
  rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq] at he
  exact max_le (axis_distance hd _ he.1) (axis_distance hd _ he.2)

end Grid

end RsaFormal.ForceFront.Fluctuation
