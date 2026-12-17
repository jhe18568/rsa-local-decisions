import SoftShelteringPoissonRain.Fluctuation.Intensity.Density

/-! # Explicit positive density floor from one raw proposal -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

def firstFloor (S : Scene) (T) :=
  (∫⁻ s in limitTimes T, noArrival (shapeE S.K) s).toReal

variable {S : Scene} {t : ℝ} {T : ℝ≥0∞}

theorem first_le (S : Scene) (T) : firstFloor S T ≤ density S T := by
  obtain ⟨r,_,h⟩ := exists_radius S
  have hs := ground_setup h plane_meas plane_turns 0
  have he (p) (hp : p ∈ ground S plane 0) :
      poseMeasure.real (ground S plane 0 ∪ plane ∩ ban S p) = shapeE S.K := by
    rw [(ground_clique S 0).union_eq hs.subset hp,exclusion_mass]
  have ha := plus_le S hs.subset T 0 r (2*r) 1
  rw [Positive.single hs T he,measureReal_def,ground_mass] at ha
  apply le_of_mul_le_mul_left _ (area_pos S)
  rw [← theta_density]
  exact ha

theorem first_at (S : Scene) (ht : 0 < t) : firstFloor S (ENNReal.ofReal t) =
    (1-Real.exp (-(shapeE S.K*t)))/shapeE S.K := by
  have he := (shape_ceiling S).1
  rw [firstFloor,exponential_at he ht,ENNReal.toReal_ofReal]
  exact div_nonneg (sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos he ht).le))) he.le

theorem first_top (S : Scene) : firstFloor S ⊤ = 1/shapeE S.K := by
  have he := (shape_ceiling S).1
  rw [firstFloor,times_top,exponential he,ENNReal.toReal_ofReal (by positivity)]

theorem early_floor (S : Scene) (ht : 0 < t) :
    (1-Real.exp (-(shapeE S.K*t)))/shapeE S.K ≤ density S (ENNReal.ofReal t) :=
  (first_at S ht).symm.trans_le (first_le _ _)

theorem first_pos (S : Scene) (hT : 0 < T) : 0 < firstFloor S T := by
  have he := (shape_ceiling S).1
  by_cases ht : T = ∞
  · rw [ht,first_top]; positivity
  have ht' := ENNReal.toReal_pos hT.ne' ht
  rw [← ENNReal.ofReal_toReal ht,first_at S ht']
  exact div_pos (sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos he ht')))) he

theorem density_pos (S : Scene) (hT : 0 < T) : 0 < density S T :=
  (first_pos _ hT).trans_le (first_le _ _)

theorem empty_zero (S : Scene) : density S 0 = 0 := by
  have ht : limitTimes 0 = ∅ := eq_empty_iff_forall_notMem.mpr fun _ h => not_lt_zero h.2
  simp [density,densityMass,ht]

end RsaFormal.ForceFront.Fluctuation
