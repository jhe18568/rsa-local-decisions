import SoftShelteringPoissonRain.Fluctuation.Tails.Annuli

/-! # Summing absolute tails before taking any signed or infinite-window limit -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Grid

variable {m : ℕ} {d c a : ℝ} {rate : ℕ → ℝ} {f : Point → ℝ}

theorem annuli_bound (hd : 0 < d)
    (hs : HasSum (fun i : ℕ => shellFactor (i+m)*rate (i+m)) a)
    (hn : ∀ i, 0 ≤ rate i)
    (hf : ∀ j ≥ m, ∀ h ∈ exterior d j, |f h| ≤ rate j) :
    (∫⁻ h in exterior d m, ‖f h‖ₑ) ≤ ENNReal.ofReal (d^2*a) := by
  have hm (i : ℕ) : MeasurableSet (annulus d (i+m)) := (near_meas _).diff (near_meas _)
  have he := (hs.mul_left (d^2))
  have hp (i) : 0 ≤ d^2 * (shellFactor (i+m)*rate (i+m)) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (by unfold shellFactor; positivity) (hn _))
  rw [annulus_union hd,lintegral_iUnion hm (annulus_disjoint hd m),← he.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg hp he.summable]
  refine ENNReal.tsum_le_tsum fun i => le_trans
    (setLIntegral_mono' (hm i) (g := fun _ => ENNReal.ofReal (rate (i+m))) ?_) ?_
  · intro h hx
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hf _ (by omega) _ hx.2)
  · rw [setLIntegral_const,annulus_volume hd,← ENNReal.ofReal_mul (hn _),mul_comm (rate _),mul_assoc]

theorem sum_tail (hd : 0 < d) (hm : Measurable f) (hb : ∀ h, |f h| ≤ c)
    (hs : HasSum (fun i : ℕ => shellFactor (i+m)*rate (i+m)) a)
    (hn : ∀ i, 0 ≤ rate i)
    (hf : ∀ j ≥ m, ∀ h ∈ exterior d j, |f h| ≤ rate j) :
    Integrable f ∧ (∫ h in exterior d m, |f h|) ≤ d^2*a := by
  have h := annuli_bound hd hs hn hf
  have hp : 0 ≤ a := by
    rw [← hs.tsum_eq]
    exact tsum_nonneg fun i => mul_nonneg (by unfold shellFactor; positivity) (hn _)
  have hi : IntegrableOn f (exterior d m) :=
    ⟨hm.aestronglyMeasurable,hasFiniteIntegral_iff_enorm.mpr (h.trans_lt ENNReal.ofReal_lt_top)⟩
  have hu : IntegrableOn f (near (radius d m)) :=
    (integrableOn_const (C := c) (near_finite _)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb _)
  refine ⟨integrableOn_univ.mp (by simpa [exterior] using hu.union hi),?_⟩
  simp_rw [← Real.norm_eq_abs]
  rw [integral_norm_eq_lintegral_enorm hm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

end RsaFormal.ForceFront.Fluctuation
