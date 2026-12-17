import SoftShelteringPoissonRain.DiskDecision.AreaLayer

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {s T C : ℝ} {d : Bool}

theorem area_term (ht : 0 < T)
    (hc : ∀ a : ℝ, 0 < a → (∫⁻ x, groundLayer d a (raw x) ∂old plane s) ≤
      ENNReal.ofReal (C*a^degree d)) (j : ℕ) :
    (∫⁻ x, ENNReal.ofReal (exp (-(j:ℝ))) * groundLayer d (radiusCut T j) (raw x)
      ∂old plane s) ≤ ENNReal.ofReal (C/(√T)^degree d * charge (degree d) j) := by
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (hc _ (radiusCut_pos ht j)) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le]
  congr 1
  rw [radiusCut,charge,div_pow]
  ring

theorem area_laplace (d : Bool) :
    ∃ K : ℝ, 0 < K ∧ ∀ s T : ℝ, 0 ≤ s → 0 < T →
      (∫⁻ x, windowPrice d (T/257) (raw x) ∂old plane s) ≤
        ENNReal.ofReal (K/(√T)^degree d) := by
  obtain ⟨C,hC,hb⟩ := mean_layer d
  refine ⟨C*layerTotal (degree d),mul_pos hC (total_pos _),fun s T hs ht => ?_⟩
  refine (lintegral_mono (μ := old plane s) (fun x => area_layers d ht (raw x))).trans ?_
  have h (j : ℕ) : AEMeasurable (fun x => ENNReal.ofReal (exp (-(j:ℝ))) *
      groundLayer d (radiusCut T j) (raw x)) (old plane s) :=
    aemeasurable_const.mul (groundLayer_meas _ _ hs)
  rw [lintegral_tsum h]
  refine (ENNReal.tsum_le_tsum (area_term ht (C := C) (d := d) (fun a => hb s a hs))).trans_eq ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun j => mul_nonneg (by positivity) (charge_pos _ _).le) ((charge_sum _).mul_left _),
    tsum_mul_left,layerTotal]
  congr 1
  ring

theorem area_upper (d : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ z T, 0 < T →
      (law plane).real (tail z d T) ≤ C / (√T)^degree d := by
  obtain ⟨K,hK,h⟩ := area_laplace d
  let c := (257:ℝ)/slotCount
  have hp := slotCount_pos
  have hc : 0 < c := by unfold c; positivity
  let B := K/(√c)^degree d
  have hB : 0 < B := by unfold B; positivity
  refine ⟨slotCount*B,by positivity,fun z T ht => ?_⟩
  have he (i : Slot) :
      (∫⁻ x, windowPrice d (T/slotCount) (raw x) ∂old plane (beginAt i (T/slotCount))) ≤
        ENNReal.ofReal (B/(√T)^degree d) := by
    have h' := h _ _ (beginAt_bounds i ht.le).1 (mul_pos hc ht)
    rw [show c*T/257 = T/slotCount by unfold c; ring,sqrt_mul hc.le,mul_pow,← div_div] at h'
    exact h'
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  refine (square_average z d ht.le).trans ((Finset.sum_le_sum (fun i _ => he i)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_assoc,ENNReal.ofReal_mul hp.le,ENNReal.ofReal_natCast]

/-- The common ground-area route. This proof does not invoke the
estimate of the small-mass event at a prescribed point. -/
theorem disk_area_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ z T, 0 < T →
      (law plane).real {ω | ENNReal.ofReal T < decisionAt z ω} ≤ C/T ∧
      deficit z T ≤ (law plane).real (liveAt z T) ∧
      (law plane).real (liveAt z T) ≤ C/√T := by
  obtain ⟨K,hK,h⟩ := area_upper true
  obtain ⟨L,hL,g⟩ := area_upper false
  refine ⟨K+L,add_pos hK hL,fun z T ht => ?_⟩
  have hu := h z T ht
  rw [tail_true,show degree true = 2 from rfl,sq_sqrt ht.le] at hu
  have hv := g z T ht
  rw [tail_false,show degree false = 1 from rfl,pow_one] at hv
  rw [measureReal_congr (decision_event z ht.le)]
  exact ⟨hu.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hL.le) ht.le),
    sub_nonneg.mp ((residuals z ht.le).2.symm ▸ measureReal_nonneg),
    hv.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left hK.le) (sqrt_nonneg _))⟩

end RsaFormal.ForceFront.DiskDecision
