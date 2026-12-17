import SoftShelteringPoissonRain.Fluctuation.LocalTest.Candidates

/-! # The measurable backward vacancy tree for a centre cell and its neighbours -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Test

open Real

variable {E : Type} [MeasurableSpace E] {B D : Set Pose} {u s v : ℝ} {S : Scene}
  {R : E → Set Pose} {f : E → Sample}

def Borel (R : E → Set Pose) := Measurable fun z : E × Pose => z.2 ∈ R z.1

theorem fixed (hd : MeasurableSet D) : Borel (fun _ : E => D) := hd.mem.comp measurable_snd

theorem Borel.comp {F : Type} [MeasurableSpace F] (h : Borel R) {g : F → E} (hg : Measurable g) :
    Borel (R ∘ g) := (show Measurable _ from h).comp (hg.prodMap measurable_id)

theorem Borel.shrink (h : Borel R) (S : Scene) {p : E → Pose} (hp : Measurable p) :
    Borel (fun e => R e \ ban S (p e)) :=
  (show Measurable _ from h).and (hit_comp S measurable_snd (hp.comp measurable_fst)).mem.not

theorem Borel.measure (h : Borel R) : Measurable fun e => poseMeasure.real (R e) :=
  (measurable_measure_prodMk_left (ν := poseMeasure) (show Measurable _ from h).setOf).ennreal_toReal

theorem vacant_joint (hd : Borel R) {u v : E → ℝ} (hu : Measurable u)
    (hv : Measurable v) (hf : Measurable f) :
    Measurable fun e => vacant (R e) (u e) (v e) (raw (f e)) :=
  all_marks hf (P := fun e p => p ∉ R e ×ˢ Ioo (u e) (v e))
    ((((show Measurable _ from hd).comp (measurable_fst.prodMk measurable_snd.fst)).and
      ((measurableSet_lt (hu.comp measurable_fst) measurable_snd.snd).mem.and
        (measurableSet_lt measurable_snd.snd (hv.comp measurable_fst)).mem)).not)

/-- A chain of k candidate selections in B, with no free centre mark
between selections, then a gap s. We may drop compatibility in this upper event. -/
def longGap (S : Scene) (B : Set Pose) (s : ℝ) : ℕ → Set Pose → ℝ → Sky → Prop
  | 0,D,u,X => 0 < poseMeasure.real D ∧ vacant D u (u+s) X
  | k+1,D,u,X => 0 < poseMeasure.real D ∧ ∃ p ∈ X, p ∈ B ×ˢ Ioi u ∧ vacant D u p.2 X ∧
      longGap S B s k (D \ ban S p.1) p.2 X

theorem gap_meas (S : Scene) (hb : MeasurableSet B) (s) (k : ℕ) (hd : Borel R)
    {u : E → ℝ} (hu : Measurable u) (hf : Measurable f) :
    Measurable fun e => longGap S B s k (R e) (u e) (raw (f e)) := by
  induction k generalizing E with
  | zero =>
    exact (measurableSet_lt measurable_const hd.measure).mem.and
      (vacant_joint hd hu (hu.add measurable_const) hf)
  | succ k ih =>
    refine (measurableSet_lt measurable_const hd.measure).mem.and (search hf
      (P := fun e p => p ∈ B ×ˢ Ioi (u e) ∧ vacant (R e) (u e) p.2 (raw (f e)) ∧
        longGap S B s k (R e \ ban S p.1) p.2 (raw (f e))) ?_)
    have hd' : Borel (R ∘ Prod.fst : E × Atom → Set Pose) := hd.comp measurable_fst
    exact ((hb.mem.comp measurable_snd.fst).and
      (measurableSet_lt (hu.comp measurable_fst) measurable_snd.snd).mem).and
      ((vacant_joint hd' (hu.comp measurable_fst) measurable_snd.snd (hf.comp measurable_fst)).and
        (ih (hd'.shrink S measurable_snd.fst) measurable_snd.snd (hf.comp measurable_fst)))

/-- f at depth k before the gap. D is the remaining part of the centre.
Its mass may be arbitrarily small. -/
def cost (S : Scene) (B : Set Pose) (s : ℝ) : ℕ → Set Pose → ℝ≥0∞
  | 0,D => if 0 < poseMeasure.real D then noArrival (poseMeasure.real D) s else 0
  | k+1,D => if 0 < poseMeasure.real D then min 1
      ((∫⁻ p in B, cost S B s k (D \ ban S p) ∂poseMeasure) * ENNReal.ofReal (1/poseMeasure.real D))
    else 0

theorem cost_meas (S : Scene) (B s) (k : ℕ) (hd : Borel R) :
    Measurable fun e => cost S B s k (R e) := by
  induction k generalizing E with
  | zero =>
    simp only [cost,noArrival]
    exact Measurable.ite (measurableSet_lt measurable_const hd.measure)
      (hd.measure.mul measurable_const).neg.exp.ennreal_ofReal measurable_const
  | succ k ih =>
    simp only [cost]
    have hp : Measurable fun z : E × Pose => cost S B s k (R z.1 \ ban S z.2) :=
      ih ((hd.comp measurable_fst).shrink S measurable_snd)
    exact Measurable.ite (measurableSet_lt measurable_const hd.measure)
      (measurable_const.min (hp.lintegral_prod_right'.mul
        (measurable_const.div hd.measure).ennreal_ofReal)) measurable_const

theorem cost_le_one (S : Scene) (B) (hs : 0 ≤ s) (k) (D) : cost S B s k D ≤ 1 := by
  cases k with
  | zero =>
    rw [cost]
    split
    · exact ENNReal.ofReal_le_one.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg measureReal_nonneg hs)))
    · exact bot_le
  | succ k => rw [cost]; split; exact min_le_left _ _; exact bot_le

end Test

end RsaFormal.ForceFront.Fluctuation
