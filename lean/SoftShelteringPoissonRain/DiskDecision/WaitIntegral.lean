import SoftShelteringPoissonRain.DiskDecision.Tilt

/-! # Normalizing the exponential comparison integral and retaining the last-time moment -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {n i l : ℕ} {z : Point} {y : Fin n} {J : Finset (Fin n)}
  {v : Fin n → ℝ} {x : Fin n → Pose}

theorem positive_increments (J : Finset (Fin n)) :
    ∀ᵐ u ∂Measure.pi (fun _ : ↥J => times), ∀ j, 0 ≤ u j := by
  refine ae_all_iff.mpr fun j => ?_
  have h : ∀ᵐ t ∂times, 0 ≤ t := (ae_restrict_mem measurableSet_Ioi).mono fun _ ht => ht.le
  exact (Measure.quasiMeasurePreserving_eval (fun _ : ↥J => times) j).ae h

theorem exp_normalization (J : Finset (Fin n)) (v : Fin n → ℝ)
    (hv : ∀ j ∈ J, 0 < v j) :
    (∫⁻ u, productDensity v J u ∂Measure.pi (fun _ : ↥J => times)) =
      ∏ j ∈ J, ENNReal.ofReal (1/v j) := by
  let e := (Fintype.equivFin ↥J).symm
  have he := measurePreserving_piCongrLeft (fun _ : ↥J => times) e
  rw [← he.lintegral_comp (productDensity_meas _ _)]
  have hh (u : Fin (Fintype.card ↥J) → ℝ) :
      productDensity v J (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e u) =
        ∏ i, noArrival (v (e i).val) (u i) := by
    symm
    apply Fintype.prod_equiv e
    intro j
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  simp_rw [hh]
  rw [time_product _ (fun i => noArrival (v (e i).val)) (fun _ => noArrival_meas _),
    Finset.prod_subtype J (p := fun i => i ∈ J) (fun i => Iff.rfl)]
  exact Fintype.prod_equiv e _ _ fun j => exponential (hv _ (e j).property)

def exponentSum (v : Fin n → ℝ) (J : Finset (Fin n)) (u : ↥J → ℝ) := ∑ j : ↥J, v j * u j

theorem exp_density (v : Fin n → ℝ) (J : Finset (Fin n)) (u : ↥J → ℝ) :
    productDensity v J u = ENNReal.ofReal (exp (-exponentSum v J u)) := by
  rw [exponentSum,← Finset.sum_neg_distrib,Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le)]
  rfl

theorem normalized_discount (v : Fin n → ℝ) (J : Finset (Fin n)) (u : ↥J → ℝ) :
    ENNReal.ofReal (exp (exponentSum v J u / 2)) * productDensity v J u =
      productDensity (fun i => v i/2) J u := by
  rw [exp_density,exp_density,← ENNReal.ofReal_mul (exp_pos _).le,← Real.exp_add,
    show exponentSum (fun i => v i/2) J u = exponentSum v J u / 2 by
      unfold exponentSum
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring]
  congr 2
  ring

theorem increment_bound (i : ℕ) (y : Fin n) (hc : (ringSlots z 0 (stampOn x 0)).card ≤ capacityAt 0)
    (hl : ∀ j ∈ J, baseArea * scale (2*l) ≤ v j)
    {u : ↥J → ℝ} (hu : ∀ j, 0 ≤ u j) :
    innerWeight z y (tilt i) J 1 x (cumulative J u) * productDensity v J u ≤
    ENNReal.ofReal timePremium * 2^l * productDensity (fun j => v j/2) J u := by
  have h₀ := Finset.sum_nonneg (s := Finset.univ) fun j _ => hu j
  have hv : baseArea * scale (2*l) * (∑ j, u j) ≤ exponentSum v J u := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hl _ j.property) (hu j)
  have hn := (mul_nonneg (mul_nonneg baseArea_pos.le (scale_pos _).le) h₀).trans hv
  have h := (inner_tilt i y hu hc).trans
    (ENNReal.ofReal_le_ofReal (eighth_bound h₀ hn hv))
  have hp := premium_pos
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hp.le,ENNReal.ofReal_pow
    (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat] at h
  exact (mul_le_mul_left h _).trans_eq (by rw [mul_assoc,normalized_discount])

theorem increment_moment (i : ℕ) (y : Fin n) (hc : (ringSlots z 0 (stampOn x 0)).card ≤ capacityAt 0)
    (hl : ∀ j ∈ J, baseArea * scale (2*l) ≤ v j) :
    (∫⁻ u, innerWeight z y (tilt i) J 1 x (cumulative J u) * productDensity v J u
        ∂Measure.pi (fun _ : ↥J => times)) ≤
      ENNReal.ofReal timePremium * 2^l * ∏ j ∈ J, ENNReal.ofReal (2/v j) := by
  have hp (j) (hj : j ∈ J) : 0 < v j/2 := half_pos
    ((mul_pos baseArea_pos (scale_pos _)).trans_le (hl j hj))
  refine le_trans (lintegral_mono_ae ((positive_increments J).mono
    fun _ h => increment_bound i y hc hl h)) ?_
  rw [lintegral_const_mul _ (productDensity_meas _ _),exp_normalization J _ hp]
  simp only [div_div_eq_mul_div,one_mul,le_refl]

end RsaFormal.ForceFront.DiskDecision
