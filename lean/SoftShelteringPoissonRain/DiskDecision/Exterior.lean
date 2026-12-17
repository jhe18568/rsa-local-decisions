import SoftShelteringPoissonRain.DiskDecision.PrefixIntegral

/-! # A weighted exterior comparison independent of the chosen stopping table -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


abbrev outsideInfo (z : Point) (i : ℕ) :=
  information (fun ω => raw ω ∩ (space (halo z (radius i)))ᶜ)

variable {n : ℕ} {z : Point} {i : ℕ} {A : Set (RowT n)} {g : RowT n → ℝ≥0∞}

theorem outside_indicator {B : Set Sample} (y : Fin n)
    (ha : MeasurableSet A) (hg : Measurable g)
    (hb : MeasurableSet[outsideInfo z i] B) :
    (∫⁻ ω in B, tally (designated z i y A) id g (raw ω) ∂storm) ≤
      comparison z i A g * storm B := by
  obtain ⟨D,hm,rfl⟩ := hb
  let P := fun X : Sky => X ∩ (space (halo z (radius i)))ᶜ ∈ D
  exact prefix_integral y ha hg (P := P) (show MeasurableSet {ω | P (raw ω)} from hm).mem
    (fun X => by simp [P,inter_assoc])

/-- Requires measurability of the *majorant* with respect to exterior raw
proposals. No independence is required for the actual exterior winners. -/
theorem exterior_comparison (y : Fin n) (ha : MeasurableSet A) (hg : Measurable g)
    {H : Sample → ℝ≥0∞} (he : Measurable[outsideInfo z i] H) :
    (∫⁻ ω, tally (designated z i y A) id g (raw ω) * H ω ∂storm) ≤
      comparison z i A g * ∫⁻ ω, H ω ∂storm := by
  let f := fun ω => tally (designated z i y A) id g (raw ω)
  have hf : Measurable f := tally_meas (designated_borel _ _ _ ha) measurable_id hg
  have h₀ : outsideInfo z i ≤ (inferInstance : MeasurableSpace Sample) := information_le _
  refine Measurable.ennreal_induction (mα := outsideInfo z i) (motive := fun G =>
    (∫⁻ ω, f ω * G ω ∂storm) ≤ comparison z i A g * ∫⁻ ω, G ω ∂storm) ?_ ?_ ?_ he
  · intro c B hb
    have hm := h₀ B hb
    have hx (ω) : f ω * B.indicator (fun _ => c) ω = B.indicator (fun x => f x * c) ω := by
      by_cases hh : ω ∈ B <;> simp [indicator,hh]
    simp_rw [hx]
    rw [lintegral_indicator hm,lintegral_mul_const _ hf,lintegral_indicator_const hm,
      mul_comm c,← mul_assoc]
    exact mul_le_mul_left (outside_indicator y ha hg hb) _
  · intro M N _ hm _ hm' hn'
    have hh : Measurable M := hm.mono h₀ le_rfl
    have hl : Measurable (fun x => f x*M x) := hf.mul hh
    simp only [Pi.add_apply,mul_add]
    rw [lintegral_add_left hl,lintegral_add_left hh,mul_add]
    exact add_le_add hm' hn'
  · intro F hm ho ha'
    have hu (j) : Measurable (F j) := (hm j).mono h₀ le_rfl
    have hv (j) : Measurable (fun x => f x * F j x) := hf.mul (hu j)
    have hh : Monotone (fun j x => f x * F j x) :=
      fun _ _ hij x => mul_le_mul_right (ho hij x) _
    simp_rw [ENNReal.mul_iSup]
    rw [lintegral_iSup hv hh,lintegral_iSup hu ho,ENNReal.mul_iSup]
    exact iSup_mono ha'

theorem plain_comparison (z i) (y : Fin n) (ha : MeasurableSet A) (hg : Measurable g) :
    (∫⁻ ω, tally (designated z i y A) id g (raw ω) ∂storm) ≤ comparison z i A g := by
  simpa using outside_indicator (z := z) (i := i) y ha hg (B := univ) MeasurableSet.univ

end RsaFormal.ForceFront.DiskDecision
