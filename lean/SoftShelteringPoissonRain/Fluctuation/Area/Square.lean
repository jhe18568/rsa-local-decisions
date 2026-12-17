import SoftShelteringPoissonRain.Fluctuation.Area.Tiles

/-! # Exact square overlaps and the pointwise finite-size correction -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

variable {L : ℝ}

def tent (L x : ℝ) := max (1-|x|/L) 0

theorem tent_meas (L) : Measurable (tent L) := by unfold tent; fun_prop

theorem tent_mem (hL : 0 < L) (x) : tent L x ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_right _ _,max_le (sub_le_self _ (div_nonneg (abs_nonneg _) hL.le)) zero_le_one⟩

theorem square_meas (z L) : MeasurableSet (Grid.square z L) :=
  measurableSet_Ico.prod measurableSet_Ico

theorem square_real (z) (hL : 0 < L) : volume.real (Grid.square z L) = L^2 := by
  rw [measureReal_def,Grid.square_mass z hL.le,ENNReal.toReal_ofReal (sq_nonneg _)]

theorem square_pos (z) (hL : 0 < L) : 0 < volume.real (Grid.square z L) := by
  rw [square_real _ hL]; positivity

theorem axis_overlap (a h : ℝ) (hL : 0 < L) :
    volume.real (Grid.axis a L ∩ (fun x => x+h) ⁻¹' Grid.axis a L) = L * tent L h := by
  have he : (fun x => x+h) ⁻¹' Grid.axis a L = Ico (a-L/2-h) (a+L/2-h) := by
    ext; simp only [Grid.axis,mem_preimage,mem_Ico,sub_le_iff_le_add,lt_sub_iff_add_lt]
  rw [he,Grid.axis,Ico_inter_Ico,Real.volume_real_Ico,tent,mul_max_of_nonneg _ _ hL.le,
    mul_sub,mul_one,mul_zero,mul_div_cancel₀ _ hL.ne']
  rcases le_total 0 h with hh|hh
  · rw [abs_of_nonneg hh,max_eq_left (show a-L/2-h ≤ a-L/2 by linarith),min_eq_right (by linarith)]
    congr 1; ring
  · rw [abs_of_nonpos hh,max_eq_right (show a-L/2 ≤ a-L/2-h by linarith),min_eq_left (by linarith)]
    congr 1; ring

theorem square_alpha (z h : Point) (hL : 0 < L) :
    alpha (Grid.square z L) h = tent L h.1 * tent L h.2 := by
  have he : Grid.square z L ∩ (fun x => x+h) ⁻¹' Grid.square z L =
      (Grid.axis z.1 L ∩ (fun x => x+h.1) ⁻¹' Grid.axis z.1 L) ×ˢ
      (Grid.axis z.2 L ∩ (fun x => x+h.2) ⁻¹' Grid.axis z.2 L) := by
    ext x; simp only [Grid.square,mem_prod,mem_inter_iff,mem_preimage,Prod.fst_add,Prod.snd_add]; tauto
  rw [alpha,overlap,he,square_real _ hL,Measure.volume_eq_prod,measureReal_prod_prod,
    axis_overlap _ _ hL,axis_overlap _ _ hL]
  field_simp

theorem square_delta (z h : Point) (hL : 0 < L) :
    1-alpha (Grid.square z L) h ≤ (|h.1|+|h.2|)/L := by
  rw [square_alpha _ _ hL,add_div]
  have h₁ := tent_mem hL h.1
  have h₂ := tent_mem hL h.2
  linarith only [show 1-|h.1|/L ≤ tent L h.1 from le_max_left _ _,
    show 1-|h.2|/L ≤ tent L h.2 from le_max_left _ _,
    mul_nonneg (sub_nonneg.mpr h₁.2) (sub_nonneg.mpr h₂.2)]

end RsaFormal.ForceFront.Fluctuation
