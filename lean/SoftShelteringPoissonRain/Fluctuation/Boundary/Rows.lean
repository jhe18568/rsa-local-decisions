import SoftShelteringPoissonRain.Fluctuation.Boundary.Mass

/-! # An integrable row bound uniform over all centre restrictions -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Grid

namespace Edge

def rowBudget (d : ℝ) (m : ℕ) := radius d m ^ 2 + d^2 * R m

theorem row_nonneg (d m) : 0 ≤ rowBudget d m :=
  add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (R_pos _).le)

variable {S : Scene} {C : Set Pose} {d t : ℝ} {m : ℕ}

theorem pair_bound (hd : 0 < d) (hr : enclosing S (d/2)) (hm : start S d t m)
    (hc : MeasurableSet C) (hs : C ⊆ plane) (T x)
    (j : ℕ) (hj : m ≤ j) (h) (he : h ∈ exterior d j) :
    |pair S T C x (x+h)| ≤ decayRate j := by
  have hh : radius d j ≤ dist x (x+h) := by
    simpa using (far_iff.mp he).le
  have hg (x) : ground S C x ⊆ poses x d :=
    fun _ h => cover_poses hd hr x ⟨hs h.1,h.2⟩
  exact (all_far hd hr (ground_meas S hc x) (ground_meas S hc (x+h))
    (hg x) (hg (x+h)) hh hm.1 (hm.more hj).2.2.1 T).trans (combined_le (hm.more hj))

theorem section_meas {F : Point → Point → ℝ} (h : Measurable (Function.uncurry F)) (x) :
    Measurable (F x) := h.comp (f := fun y : Point => (x,y)) measurable_prodMk_left

theorem row_bound (hd : 0 < d) (hr : enclosing S (d/2)) (hm : start S d t m)
    (hc : MeasurableSet C) (hs : C ⊆ plane) (T x) :
    Integrable (pair S T C x) ∧ (∫ y, |pair S T C x y|) ≤ rowBudget d m := by
  let f := fun h => pair S T C x (x+h)
  let b := radius d m
  have ha : Measurable (pair S T C x) :=
    section_meas (pair_meas S T hc) x
  have hf : Measurable f := ha.comp (measurable_const.add measurable_id)
  have hb (h) : |f h| ≤ 1/4 := cov_quarter _ (event_measurable _ _ hc _)
  obtain ⟨hi,ht⟩ := sum_tail hd hf hb (R_series m) rate_nonneg (pair_bound hd hr hm hc hs T x)
  refine ⟨((measurePreserving_add_left volume x).integrable_comp ha.aestronglyMeasurable).mp hi,?_⟩
  have he : (∫ h in near b, |f h|) ≤ b^2 := by
    refine (integral_mono hi.abs.integrableOn (integrableOn_const (C := (1/4:ℝ))
      (near_finite b)) hb).trans_eq ?_
    rw [setIntegral_const,smul_eq_mul,near_volume (by unfold b radius; positivity)]; ring
  have h₀ : (∫ y, |pair S T C x y|) = (∫ h, |f h|) :=
    (integral_add_left_eq_self (fun y => |pair S T C x y|) x).symm
  rw [h₀,← integral_add_compl (near_meas b) hi.abs]
  exact add_le_add he ht

theorem row_part (hd : 0 < d) (hr : enclosing S (d/2)) (hm : start S d t m)
    (hc : MeasurableSet C) (hs : C ⊆ plane) (T x) (W : Set Point) :
    ‖∫ y in W, pair S T C x y‖ ≤ rowBudget d m := by
  obtain ⟨hi,he⟩ := row_bound hd hr hm hc hs T x
  rw [Real.norm_eq_abs]
  exact abs_integral_le_integral_abs.trans ((setIntegral_le_integral hi.abs
    (Eventually.of_forall fun _ => abs_nonneg _)).trans he)

end Edge

end RsaFormal.ForceFront.Fluctuation
