import SoftShelteringPoissonRain.Fluctuation.Area.Thermodynamic

/-! # Exact weights of the constructed half-open tiles in a square observation window -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

variable {u b L : ℝ}

def clippedPrice (L b u : ℝ) (i : ℤ) :=
  tentPrice L (max (-b) (i*u)) (min b ((i+1:ℝ)*u))

theorem clipped_price (hL : 0 < L) (b u : ℝ) (i : ℤ) :
    (∫ x in Icc (-b) b ∩ Ico (i*u) ((i+1:ℝ)*u), tent L x) = clippedPrice L b u i := by
  have he : Icc (-b) b ∩ Ico (i*u) ((i+1:ℝ)*u) =ᵐ[volume]
      Icc (-b) b ∩ Icc (i*u) ((i+1:ℝ)*u) := by
    filter_upwards [Ico_ae_eq_Icc (a := i*u) (b := (i+1:ℝ)*u)] with x hx
    exact propext (and_congr Iff.rfl (iff_of_eq hx))
  rw [setIntegral_congr_set he,Icc_inter_Icc,tent_price hL]; rfl

theorem tiles_price (hu : 0 < u) (hL : 0 < L) (z : Point) (i : (tiles b hu).ι) :
    (tiles b hu).wt (alpha (Grid.square z L)) i =
      clippedPrice L b u i.val.1 * clippedPrice L b u i.val.2 := by
  let F : Frame := ⟨0,1,1,u⟩
  change (∫ h in near b ∩ F.tile i.val, alpha (Grid.square z L) h) = _
  unfold near
  rw [Frame.tile_eq (F := F) hu,prod_inter_prod,Measure.volume_eq_prod]
  simp_rw [square_alpha z _ hL]
  rw [setIntegral_prod_mul (tent L) (tent L),clipped_price hL,clipped_price hL]

end RsaFormal.ForceFront.Fluctuation
