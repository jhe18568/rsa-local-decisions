import SoftShelteringPoissonRain.DiskDecision.SquareAverage
import SoftShelteringPoissonRain.DiskDecision.Laplace

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {z x : Point} {s b T h : ℝ}

theorem ball_in_square (hz : z ∈ padded 0) (hx : euclid x z < 6) : x ∈ padded 6 := by
  have he := (sq_lt_sq₀ (euclid_nn _ _) (by norm_num)).mpr hx
  rw [euclid_sq] at he
  have h₁ : |x.1-z.1| < 6 := by
    rw [← sq_lt_sq₀ (abs_nonneg _) (by norm_num),sq_abs]
    linarith [sq_nonneg (x.2-z.2)]
  have h₂ : |x.2-z.2| < 6 := by
    rw [← sq_lt_sq₀ (abs_nonneg _) (by norm_num),sq_abs]
    linarith [sq_nonneg (x.1-z.1)]
  obtain ⟨⟨h₃,h₄⟩,⟨h₅,h₆⟩⟩ := hz
  exact ⟨by constructor <;> linarith [abs_lt.mp h₁],by constructor <;> linarith [abs_lt.mp h₂]⟩

theorem mass_le_square (hz : z ∈ padded 0) (ω : Sample) :
    mass z (raw ω) ≤ squareMass (raw ω) := by
  have hc : (positions (arena z) (raw ω)).Countable :=
    ((raw_countable ω).mono (show winnersAt (arena z) (raw ω) ⊆ raw ω from
      fun _ h => h.1)).image _
  have he : ∀ᵐ p ∂poseMeasure, ∀ q ∈ positions (arena z) (raw ω), euclid p.2 q.2 ≠ 1 :=
    (ae_ball_iff hc).mpr fun _ _ => measure_eq_zero_iff_ae_notMem.mp (Disk.tangent_null _ _)
  rw [← squareField_mass]
  apply ENNReal.toReal_mono (squareField_bounded _).measure_lt_top.ne
  apply measure_mono_ae
  filter_upwards [he] with p hp hh
  refine ⟨hh.1.1.1,ball_in_square hz hh.1.2,strict_transfer (u := z) 0 ?_⟩
  intro q hq
  exact lt_of_le_of_ne (le_of_not_gt fun ht =>
    hh.2 ⟨q,hq,(Disk.collision rfl _ _).mpr ht⟩) (hp q hq).symm

theorem square_low (ω : Sample) (hh : Small h)
    (hm : squareMass (raw ω) < π/16*h^2) :
    lowField (1/2,1/2) (raw ω) h :=
  low_of_mass hh ((mass_le_square (by norm_num [padded]) ω).trans_lt hm)

theorem slab_le (d) (hz : z ∈ padded 0) (hs : 0 ≤ s) (hb : 0 ≤ b) :
    (∫⁻ x, slabPrice d s b z x ∂old plane s) ≤
      ENNReal.ofReal (∫ x, price z d b (raw x) ∂old plane s) := by
  have hp (x) := price_bounds z d hb (raw x)
  have hi : Integrable (fun x => price z d b (raw x)) (old plane s) :=
    Integrable.of_bound (price_meas _ _ _).aestronglyMeasurable 1
      (Eventually.of_forall fun x => (Real.norm_of_nonneg (hp x).1).trans_le (hp x).2)
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => (hp x).1)]
  apply lintegral_mono_ae
  filter_upwards [old_regular (arena z) plane_meas s,old_support plane s] with x hr hx
  simp only [slabPrice,checkAt_eq _ _ hs hx hr,price]
  split
  · exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (mass_le_square hz x) hb)))
  · exact bot_le

theorem square_charge (d : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ s T : ℝ, 0 ≤ s → 0 < T →
      (∫⁻ x, windowPrice d (T/slotCount) (raw x) ∂old plane s) ≤
        ENNReal.ofReal (C / (√T)^degree d) := by
  obtain ⟨K,hK,h⟩ := laplace d
  let c := (257:ℝ)/slotCount
  have hp := slotCount_pos
  have hc : 0 < c := by unfold c; positivity
  refine ⟨K/(√c)^degree d,by positivity,fun s T hs ht => ?_⟩
  rw [← averaged_charge d hs,← mul_one (ENNReal.ofReal _),← padded_unit,← setLIntegral_const]
  apply setLIntegral_mono' (padded_meas _)
  intro u hu
  refine (slab_le d hu hs (div_nonneg ht.le hp.le)).trans (ENNReal.ofReal_le_ofReal ?_)
  have he := h u s _ (mul_pos hc ht)
  rw [show c*T/257 = T/slotCount by unfold c; ring,sqrt_mul hc.le,mul_pow,← div_div] at he
  exact he

/-- The unit-square averaging route gives the same uniform powers, without
any unproved exchange of a spatial integral and a late-time equivalent. -/
theorem square_upper (d : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ z T, 0 < T →
      (law plane).real (tail z d T) ≤ C / (√T)^degree d := by
  obtain ⟨K,hK,h⟩ := square_charge d
  have hp := slotCount_pos
  refine ⟨slotCount*K,by positivity,fun z T ht => ?_⟩
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  refine (square_average z d ht.le).trans ((Finset.sum_le_sum
    (fun i _ => h _ _ (beginAt_bounds i ht.le).1 ht)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_assoc,ENNReal.ofReal_mul hp.le,ENNReal.ofReal_natCast]

end RsaFormal.ForceFront.DiskDecision
