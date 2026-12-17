import SoftShelteringPoissonRain.Fluctuation.Modulus.Sharp

/-! # A shape-specific modulus from inner regularity, even without perimeter data -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open scoped symmDiff

variable {S : Scene} {D : Set Point} {x y : Point} {u ε : ℝ}

theorem margin_shift (hd : MeasurableSet D) (hm : Metric.cthickening u D ⊆ interior S.K)
    (h : euclid x y ≤ u) :
    poseMeasure.real (ground S plane x \ ground S plane y) ≤ volume.real (interior S.K \ D) := by
  have he := fiber_mass ((show MeasurableSet (interior S.K) from isOpen_interior.measurableSet).diff hd) x
  rw [measureReal_def,measureReal_def,← he]
  refine ENNReal.toReal_mono (he.trans_ne (measure_ne_top_of_subset sdiff_subset (interior_finite S)))
    (measure_mono ?_)
  rintro p ⟨hp,hp'⟩
  rw [in_fiber]
  refine ⟨(in_fiber _ _ _).mp hp.2,fun hh => hp' ⟨hp.1,(in_fiber _ _ _).mpr (hm ?_)⟩⟩
  refine Metric.mem_cthickening_of_dist_le _ _ _ _ hh ((sup_le_euclid _ _).trans ?_)
  rwa [euclid_rigid,euclid_sym]

theorem margin_modulus (hd : MeasurableSet D) (hm : Metric.cthickening u D ⊆ interior S.K)
    (h : euclid x y ≤ u) (T) :
    |kernel S T x-kernel S T y| ≤ volume.real (interior S.K \ D) / area S := by
  refine (shift_bound S T x y).trans ?_
  rw [shiftMass,measureReal_symmDiff_eq (ground_meas S plane_meas _) (ground_meas S plane_meas _)
    (ground_bounded _ _).measure_lt_top.ne (ground_bounded _ _).measure_lt_top.ne]
  have h₁ := margin_shift hd hm h
  have h₂ := margin_shift hd hm ((euclid_sym y x).trans_le h)
  refine (mul_le_mul (div_le_div_of_nonneg_right (density_le S T) (by norm_num : (0:ℝ) ≤ 2))
    (add_le_add h₁ h₂) (add_nonneg measureReal_nonneg measureReal_nonneg)
      (by have := area_pos S; positivity)).trans_eq ?_
  ring

theorem uniform_modulus (S : Scene) (he : 0 < ε) :
    ∃ u > 0, ∀ T x y, euclid x y ≤ u → |kernel S T x-kernel S T y| ≤ ε := by
  obtain ⟨D,hd,hk,hf⟩ := isOpen_interior.measurableSet.exists_isCompact_sdiff_lt
    (interior_finite S) (ENNReal.ofReal_pos.mpr (mul_pos he (area_pos S))).ne'
  obtain ⟨u,hu,hm⟩ := hk.exists_cthickening_subset_open isOpen_interior hd
  exact ⟨u,hu,fun T _ _ h => (margin_modulus hk.measurableSet hm h T).trans
    ((div_le_iff₀ (area_pos S)).mpr (ENNReal.toReal_lt_of_lt_ofReal hf).le)⟩

end RsaFormal.ForceFront.Fluctuation
