import SoftShelteringPoissonRain.DiskDecision.PoseSlice

/-! # The annular inequalities in the inner-increment coordinates of the paper -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {n : ℕ} {J : Finset (Fin n)} {i : ℕ} {z : Point} {y : Fin n} {δ : ℝ}
  {B : Set (Fin n → Pose)} {g : RowT n → ℝ≥0∞}

def innerWeight (z : Point) (y : Fin n) (δ : ℝ)
    (J : Finset (Fin n)) (g : RowT n → ℝ≥0∞) (x : Fin n → Pose) (t : ↥J → ℝ) :=
  retained z y δ g (stampOn x (innerOnly J t))

/-- Position law on the full table and Lebesgue measure on each positive
inner waiting increment. Only one factor per inner label is present. -/
def beltIntegral (z : Point) (i : ℕ) (y : Fin n) (δ : ℝ) (J : Finset (Fin n))
    (B : Set (Fin n → Pose)) (g : RowT n → ℝ≥0∞) :=
  ∫⁻ x in B, ∫⁻ u, innerWeight z y δ J g x (cumulative J u) *
    productDensity (positionRates z i x) J u ∂Measure.pi (fun _ : ↥J => times)
    ∂iidArray poseMeasure n

theorem inner_eq {x} (hl : Layout z i J x) (hy : y ∈ J) (hi : i = 0 → δ = 0)
    (hg : Measurable g) (hr : InnerTimes J g) :
    (∫⁻ t in orderedTimes J, markWeight z i y δ g (stampOn x t) *
       waitingPrice (positionRates z i x) J (stampOn x t) ∂iidArray times n) =
      ∫⁻ u, innerWeight z y δ J g x (cumulative J u) *
        productDensity (positionRates z i x) J u ∂Measure.pi (fun _ : ↥J => times) := by
  have hm : Measurable (innerWeight z y δ J g x) :=
    (retained_meas z y δ hg).comp (innerOnly_meas J x)
  refine Eq.trans ?_ (comparison_density J (positionRates z i x) x hm)
  apply setLIntegral_congr_fun (orderedTimes_meas J)
  intro t ht
  have he := discount_split z i (q := stampOn x t) hl.1 ht.1 δ
  rw [hl.slots t] at he
  dsimp only [markWeight,innerWeight]
  rw [he,← keep_inside hl hy hi hr]
  unfold retained
  change _ * (_ * ∏ j ∈ Jᶜ, outerClock (t j)) * _ = _
  ac_rfl

theorem compare_by_increments (hb : MeasurableSet B) (hl : ∀ x ∈ B, Layout z i J x)
    (hy : y ∈ J) (hi : i = 0 → δ = 0) (hg : Measurable g) (hr : InnerTimes J g) :
    comparison z i (sliceRows J B) (markWeight z i y δ g) = beltIntegral z i y δ J B g := by
  rw [comparison_slice J hb hl (markWeight_meas z i y δ hg)]
  exact setLIntegral_congr_fun hb fun x hx => inner_eq (hl x hx) hy hi hg hr

theorem interior_comparison (I : Finset ℕ) (hI : ∀ i ∈ I, 0 < i) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ z n (y : Fin n) J (B : Set (Fin n → Pose)) (g : RowT n → ℝ≥0∞),
      MeasurableSet B → (∀ x ∈ B, Layout z 0 J x) → y ∈ J → Measurable g →
      InnerTimes J g → (∫⁻ ω, firstWeight z I y (sliceRows J B) g ω ∂storm) ≤
        beltIntegral z 0 y 0 J B g * K := by
  obtain ⟨K,hK,h⟩ := first_belt I hI
  refine ⟨K,hK,?_⟩
  intro z m y J B g hb hl hy hg hr
  rw [← compare_by_increments hb hl hy (fun _ => rfl) hg hr]
  exact h _ _ _ _ _ (sliceRows_meas _ hb) hg

theorem annular_comparison (hi : 0 < i) (δ : ℝ) (hb : MeasurableSet B)
    (hl : ∀ x ∈ B, Layout z i J x) (hy : y ∈ J) (hg : Measurable g) (hr : InnerTimes J g) :
    (∫⁻ ω, physicalWeight z i y δ (sliceRows J B) g ω ∂storm) ≤
      beltIntegral z i y δ J B g :=
  (further_belt z i y δ (sliceRows_meas _ hb) hg).trans_eq
    (compare_by_increments hb hl hy (fun h => (hi.ne' h).elim) hg hr)

theorem positions_only (J : Finset (Fin n)) (G : (Fin n → Pose) → ℝ≥0∞) :
    InnerTimes J (fun q => G (poseTable q)) := fun _ _ _ _ => rfl

end RsaFormal.ForceFront.DiskDecision
