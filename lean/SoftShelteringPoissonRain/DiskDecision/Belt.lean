import SoftShelteringPoissonRain.DiskDecision.TableWeight

/-! # Both annular comparison inequalities for actual weighted prefix tables -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {n : ℕ} {A : Set (RowT n)} {g : RowT n → ℝ≥0∞}

theorem physicalWeight_meas (z i) (y : Fin n) (δ : ℝ)
    (ha : MeasurableSet A) (hg : Measurable g) : Measurable (physicalWeight z i y δ A g) := by
  have ht := cutTime_meas z i y ha
  have hm : Measurable (fun q : RowT n => (q y).2) := (measurable_pi_apply y).snd
  exact (tally_meas (designated_borel z i y ha) measurable_id
    (hg.mul (timeWeight_meas.comp hm))).mul
    (((measurable_const.mul (logScore_meas z {i} ht).ennreal_toReal).add
      (measurable_const.mul (logScore_meas z {0} ht).ennreal_toReal)).exp.ennreal_ofReal)

def firstWeight (z : Point) (I : Finset ℕ) (y : Fin n) (A : Set (RowT n))
    (g : RowT n → ℝ≥0∞) (ω : Sample) :=
  physicalWeight z 0 y 0 A g ω * ringWeight z I (raw ω) (cutTime z 0 y A ω)

theorem firstWeight_meas (z I) (y : Fin n) (ha : MeasurableSet A) (hg : Measurable g) :
    Measurable (firstWeight z I y A g) :=
  (physicalWeight_meas _ _ _ _ ha hg).mul (ringWeight_meas _ _ (cutTime_meas _ _ _ ha))

theorem first_belt (I : Finset ℕ) (hi : ∀ i ∈ I, 0 < i) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (z : Point) (n : ℕ) (y : Fin n)
      (A : Set (RowT n)) (g : RowT n → ℝ≥0∞), MeasurableSet A → Measurable g →
        (∫⁻ ω, firstWeight z I y A g ω ∂storm) ≤
          comparison z 0 A (markWeight z 0 y 0 g) * K := by
  obtain ⟨K,hK,hb⟩ := weighted_exterior I hi
  refine ⟨K,hK,fun z n y A g ha hg => ?_⟩
  refine le_trans ?_ (hb z n y A _ (cutTime z 0 y A) ha (markWeight_meas _ _ _ _ hg))
  apply lintegral_mono_ae
  filter_upwards [distinct univ,plane_regular z] with ω hd hr
  rw [firstWeight,physicalWeight_eq z 0 y 0 ha hd hr]

theorem further_belt (z i) (y : Fin n) (δ : ℝ) (ha : MeasurableSet A) (hg : Measurable g) :
    (∫⁻ ω, physicalWeight z i y δ A g ω ∂storm) ≤
      comparison z i A (markWeight z i y δ g) := by
  refine le_trans ?_ (plain_comparison z i y ha (markWeight_meas z i y δ hg))
  apply lintegral_mono_ae
  filter_upwards [distinct univ,plane_regular z] with ω hd hr
  exact (physicalWeight_eq z i y δ ha hd hr g).le

theorem ring_before {z : Point} {i : ℕ} (hi : 0 < i) (q : RowT n) :
    ringSlots z 0 q ⊆ innerList z i q := by
  intro j hj
  have hf := (Finset.mem_filter.mp hj).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf.1.1,?_⟩
  linarith [(fringe_in hf).2,radius_gap hi]

theorem outer_product (z i) {q : RowT n} (hv : ∀ j, (q j).1 ∈ halo z (radius i))
    (ht : ∀ j, 0 < (q j).2) :
    exp (-2 * tableLog z i q) = ∏ j ∈ (innerList z i q)ᶜ, ((1+(q j).2)^2)⁻¹ := by
  have he : ringSlots z i q = (innerList z i q)ᶜ := by
    ext j
    simp only [ringSlots,innerList,fringe,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_compl,Set.mem_sdiff,hv j]
  rw [tableLog,he,Finset.mul_sum,exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  have hh := ht j
  rw [lateLog,neg_mul,exp_neg,two_mul,exp_add,exp_log (by positivity),sq]

end RsaFormal.ForceFront.DiskDecision
