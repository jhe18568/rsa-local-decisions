import SoftShelteringPoissonRain.Fluctuation.Checks.TwoBoxes

/-! # Strictly positive probability for the two outer boxes and a dry remainder -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Grid
namespace Naive

def pattern (t : ℝ) (X : Sky) :=
  vacant rest 0 t X ∧ ¬vacant west 0 t X ∧ ¬vacant east 0 t X

theorem dry (D : Set Pose) (hd : MeasurableSet D) (t : ℝ) :
    Measurable (fun ω => vacant D 0 t (raw ω)) :=
  (vacant_meas hd 0).comp (f := Prod.mk t) measurable_prodMk_left

theorem west_dry (t) : Measurable (fun ω => vacant west 0 t (raw ω)) := dry west (Grid.poses_meas _ _) t

theorem east_dry (t) : Measurable (fun ω => vacant east 0 t (raw ω)) := dry east (Grid.poses_meas _ _) t

theorem pattern_meas (t) : Measurable (fun ω => pattern t (raw ω)) :=
  (dry rest rest_meas t).and ((west_dry t).not.and (east_dry t).not)

theorem damp (z : Point) {t} (ht : 0 < t) :
    0 < storm {ω | ¬vacant (poses z (1/10)) 0 t (raw ω)} := by
  let D := Grid.poses z (1/10)
  change 0 < storm {ω | vacant D 0 t (raw ω)}ᶜ
  rw [measure_compl (dry D (Grid.poses_meas _ _) _).setOf (measure_ne_top _ _),measure_univ,
    vacant_prob (Grid.poses_meas _ _) (poses_bounded _ _) le_rfl ht.le,side_mass,sub_zero]
  exact tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr
    (neg_neg_of_pos (by positivity))))

theorem pattern_pos {t} (ht : 0 < t) : 0 < storm {ω | pattern t (raw ω)} := by
  let P := fun X => ¬vacant west 0 t X
  let Q := fun X => ¬vacant east 0 t X
  let R := vacant rest 0 t
  have hp : ReadsPart (west ×ˢ Ioo 0 t) P := fun X => not_congr (vacant_part _ _ _ X)
  have hq : ReadsPart (east ×ˢ Ioo 0 t) Q := fun X => not_congr (vacant_part _ _ _ X)
  have hpq : storm {ω | P (raw ω) ∧ Q (raw ω)} =
      storm {ω | P (raw ω)} * storm {ω | Q (raw ω)} :=
    parts ((Grid.poses_meas _ _).prod measurableSet_Ioo)
      (west_dry t).not (east_dry t).not hp (hq.mono fun _ h e => disjoint_left.mp apart e.1 h.1)
  have hr : ReadsPart (rest ×ˢ Ioo 0 t)ᶜ (fun X => P X ∧ Q X) := by
    intro X
    exact and_congr (hp.mono (B := (rest ×ˢ Ioo (0:ℝ) t)ᶜ) (fun _ h e => e.1.2 (.inl h.1)) X)
      (hq.mono (B := (rest ×ˢ Ioo (0:ℝ) t)ᶜ) (fun _ h e => e.1.2 (.inr h.1)) X)
  have he : storm {ω | pattern t (raw ω)} =
      storm {ω | R (raw ω)} * storm {ω | P (raw ω) ∧ Q (raw ω)} :=
    parts (rest_meas.prod measurableSet_Ioo) (dry rest rest_meas t)
      ((west_dry t).not.and (east_dry t).not) (vacant_part _ _ _) hr
  rw [he,hpq]
  refine ENNReal.mul_pos (ne_of_gt ?_) (ENNReal.mul_pos (damp _ ht).ne' (damp _ ht).ne').ne'
  unfold R
  rw [vacant_prob rest_meas ((poses_bounded _ _).subset sdiff_subset)
    le_rfl ht.le]
  exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)

end Naive

end RsaFormal.ForceFront.Fluctuation
