import SoftShelteringPoissonRain.Pocket.Separation

/-! # Uniform angular control on every ray, including sector boundaries -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

theorem close_cos {x t d u : ℝ} (h : |x-t| ≤ d) (hd : d ≤ π) (hu : |u| ≤ 1/100) :
    cos d - 1/100 ≤ cos (x-(t+u)) := by
  have he := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hd h
  rw [cos_abs] at he
  have ht := abs_cos_sub_cos_le (x-t) (x-(t+u))
  rw [show x-t-(x-(t+u)) = u by ring] at ht
  linarith [(abs_le.mp ht).2]

theorem inner_sector {a : Box} (h : Valid a) (x : ℝ) :
    ∃ i, 9/20 ≤ cos (x-alpha a i) := by
  let y := toIcoMod two_pi_pos (-π/3) x
  have hy : y ∈ Ico (-π/3) (-π/3+2*π) := toIcoMod_mem_Ico _ _ _
  have help (i : Fin 3) (hi : |y-direction i| ≤ π/3) :
      9/20 ≤ cos (x-alpha a i) := by
    have he : cos (y-alpha a i) = cos (x-alpha a i) :=
      (cos_periodic.sub_const _).sub_zsmul_eq _
    rw [← he]
    exact le_trans (by rw [cos_pi_div_three]; norm_num :
      (9:ℝ)/20 ≤ cos (π/3)-1/100) (close_cos hi (by linarith [pi_pos]) (h.tilt _))
  rcases le_total y (π/3) with h₁|h₁
  · exact ⟨0,help 0 (by rw [abs_le]; norm_num [direction]; constructor <;> linarith [hy.1])⟩
  rcases le_total y π with h₂|h₂
  · exact ⟨1,help 1 (by rw [abs_le]; norm_num [direction]; constructor <;> linarith)⟩
  · exact ⟨2,help 2 (by rw [abs_le]; norm_num [direction]; constructor <;> linarith [hy.2])⟩

theorem six_sectors {a : Box} (h : Valid a) (x : ℝ) :
    (∃ i, 4/5 ≤ cos (x-alpha a i)) ∨ (∃ i, 4/5 ≤ cos (x-guardAngle a i)) := by
  let y := toIcoMod two_pi_pos (-π/6) x
  have hy : y ∈ Ico (-π/6) (-π/6+2*π) := toIcoMod_mem_Ico _ _ _
  have help (b u) (hu : |u| ≤ 1/100) (hi : |y-b| ≤ π/6) :
      4/5 ≤ cos (x-(b+u)) := by
    have he : cos (y-(b+u)) = cos (x-(b+u)) :=
      (cos_periodic.sub_const _).sub_zsmul_eq _
    rw [← he]
    have hh : 4/5 ≤ cos (π/6) - 1/100 := by
      rw [cos_pi_div_six]
      nlinarith [sqrt_nonneg 3,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    exact hh.trans (close_cos hi (by linarith [pi_pos]) hu)
  have h₀ i := help (direction i) _ (h.tilt i)
  have h₁ i := help (middle i) _ (h.angle i)
  rcases le_total y (π/6) with e₀|e₀
  · left; exact ⟨0,h₀ 0 (by rw [abs_le]; norm_num [direction]; constructor <;> linarith [hy.1])⟩
  rcases le_total y (π/2) with e₁|e₁
  · right; exact ⟨0,h₁ 0 (by rw [abs_le]; norm_num [direction,middle]; constructor <;> linarith)⟩
  rcases le_total y (5*π/6) with e₂|e₂
  · left; exact ⟨1,h₀ 1 (by rw [abs_le]; norm_num [direction]; constructor <;> linarith)⟩
  rcases le_total y (7*π/6) with e₃|e₃
  · right; exact ⟨1,h₁ 1 (by rw [abs_le]; norm_num [direction,middle]; constructor <;> linarith)⟩
  rcases le_total y (3*π/2) with e₄|e₄
  · left; exact ⟨2,h₀ 2 (by rw [abs_le]; norm_num [direction]; constructor <;> linarith)⟩
  · right; exact ⟨2,h₁ 2 (by rw [abs_le]; norm_num [direction,middle]; constructor <;> linarith [hy.2])⟩

end RsaFormal.ForceFront.Pocket
