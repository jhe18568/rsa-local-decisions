import SoftShelteringPoissonRain.Fluctuation.LocalPrice.Interior

/-! # Replacing a positive residual measure by existence of an open set under a null-boundary hypothesis -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace LocalPrice
open Grid

theorem plane_measure :
    poseMeasure = (ENNReal.ofReal (2*Real.pi))⁻¹ • (volume : Measure Pose).restrict plane := by
  rw [poseMeasure,orientMeasure,Measure.prod_smul_left,plane,Measure.volume_eq_prod ℝ Point,
    ← Measure.prod_restrict,Measure.restrict_univ]

theorem open_ball {D : Set Pose} (hs : D ⊆ plane) (he : poseMeasure (frontier D) = 0) :
    0 < poseMeasure D ↔ ∃ x : Pose, ∃ r > 0, Metric.ball x r ⊆ D := by
  constructor
  · intro h
    have hi : (interior D).Nonempty := by
      by_contra! hn
      have hsub : D ⊆ frontier D := fun _ hp => ⟨subset_closure hp,by simp [hn]⟩
      exact h.ne' (measure_mono_null hsub he)
    obtain ⟨x,hx⟩ := hi
    obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    exact ⟨x,r,hr,hb.trans interior_subset⟩
  · rintro ⟨x,r,hr,h⟩
    refine lt_of_lt_of_le ?_ (measure_mono h)
    rw [plane_measure,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply measurableSet_ball,
      inter_eq_self_of_subset_left (h.trans hs)]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (Metric.isOpen_ball.measure_pos volume ⟨x,Metric.mem_ball_self hr⟩).ne'

/-- This predicate has no measure quantifier. Every nonselected centre
proposal has to be stopped. The open ball is in the pose chart. -/
def witness (S : Scene) (d t : ℝ) (X Y : Sky) :=
  Y ⊆ boxes d ×ˢ Ioo 0 t ∧
  (∀ p ∈ Y, ∀ q ∈ Y, p ≠ q → ¬S.collide p.1 q.1) ∧
  (∀ p ∈ X, p ∈ poses 0 d ×ˢ Ioo 0 t → Positive.stops S Y p) ∧
  ∃ x : Pose, ∃ r > 0, Metric.ball x r ⊆ Positive.residual S (poses 0 d) Y

theorem witness_iff {S : Scene} {d t : ℝ} {n : ℕ} (x : RowT n)
    (he : ∀ I : Finset (Fin n),
      poseMeasure (frontier (Positive.residual S (poses 0 d) (x '' (I : Set (Fin n))))) = 0) :
    x ∈ closed S d t n ↔
      ∀ I : Finset (Fin n), ¬witness S d t (range x) (x '' (I : Set (Fin n))) := by
  refine forall_congr' fun I => not_congr ?_
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (open_ball (fun p hp => poses_sub 0 d hp.1) (he I))))

end LocalPrice

end RsaFormal.ForceFront.Fluctuation
