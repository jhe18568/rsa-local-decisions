import SoftShelteringPoissonRain.Positive.Tests

/-! # The price of all forbidden proposals, including tests of infinite duration -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

def decay (u : ℝ≥0∞) := if u = ⊤ then (0 : ℝ≥0∞) else ENNReal.ofReal (Real.exp (-u.toReal))

theorem decay_finite {u} (h : u ≠ ⊤) : decay u = ENNReal.ofReal (Real.exp (-u.toReal)) :=
  ite_eq_right h

@[simp] theorem decay_zero : decay 0 = 1 := by simp [decay]

@[simp] theorem decay_top : decay ⊤ = 0 := by simp [decay]

theorem decay_pos {u} : 0 < decay u ↔ u ≠ ⊤ := by
  by_cases h : u = ⊤
  · simp [h]
  · simp [decay_finite h,h,Real.exp_pos]

theorem no_rain {D : Sky} (hd : MeasurableSet D) :
    storm {ω | ∀ p ∈ raw ω, p ∉ D} = decay (base D) := by
  by_cases ht : base D = ⊤
  · rw [ht,decay_top]
    have hlim : Tendsto (fun t : ℝ => ENNReal.ofReal (Real.exp (-t))) atTop (nhds 0) := by
      simpa only [Function.comp_def,ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    have hm : Monotone (fun k => box k ∩ D) :=
      fun _ _ h => inter_subset_inter_left _ (box_mono h)
    have he : (⋃ k, box k ∩ D) = D :=
      Set.ext fun p => by simp [← iUnion_inter,show p ∈ ⋃ k, box k from mem_iUnion.mpr (in_box p)]
    have hs := hm.measure_iUnion (μ := base)
    rw [he,ht] at hs
    refine le_bot_iff.mp (ge_of_tendsto hlim ?_)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht'
    obtain ⟨k,hk⟩ := lt_iSup_iff.mp (hs ▸ (ENNReal.ofReal_lt_top (r := t)))
    have hf : base (box k ∩ D) ≠ ⊤ :=
      measure_ne_top_of_subset inter_subset_left Metric.isBounded_closedBall.measure_lt_top.ne
    have : IsFiniteMeasure (base.restrict (box k ∩ D)) := isFiniteMeasure_restrict.mpr hf
    have hx : t < base.real (box k ∩ D) := by
      simpa only [ENNReal.toReal_ofReal ht',measureReal_def] using
        (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hf).mpr hk
    refine (measure_mono (show {ω | ∀ p ∈ raw ω, p ∉ D} ⊆
      {ω | ∀ p ∈ raw ω, p ∉ box k ∩ D} from fun _ h p hp hh => h p hp hh.2)).trans ?_
    rw [void_law base ((box_meas k).inter hd)]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hx.le))
  · have : IsFiniteMeasure (base.restrict D) := isFiniteMeasure_restrict.mpr ht
    exact (void_law base hd).trans (decay_finite ht).symm

theorem raw_countable (ω : Sample) : (raw ω).Countable :=
  countable_iUnion fun k => (finite_range (ω k).2).countable

namespace Task
variable {Q : Task} {S : Scene} {Y Z : Sky}

def forbidden (Q : Task) (S : Scene) (Y : Sky) := {p ∈ Q.A | ¬ stops S Y p}

def price (Q : Task) (S : Scene) (Y : Sky) := base (Q.forbidden S Y)

def weight (Q : Task) (S : Scene) (Y : Sky) :=
  if Q.asks Y then decay (Q.price S Y) else 0

theorem forbidden_meas (hb : Q.Borel) (S : Scene) (hy : Y.Countable) :
    MeasurableSet (Q.forbidden S Y) := by
  have he : {p | stops S Y p} = ⋃ q ∈ Y, {p : Atom | q.2 ≤ p.2 ∧ S.collide p.1 q.1} := by
    ext p; simp only [mem_iUnion,mem_ofPred_eq,stops,exists_prop]
  have hm : MeasurableSet {p | stops S Y p} := by
    rw [he]
    exact MeasurableSet.biUnion hy fun _ _ => (measurableSet_le measurable_const
      measurable_snd).inter (hit_comp S measurable_fst measurable_const)
  exact hb.test.diff hm

theorem enough_meas (hb : Q.Borel) (S : Scene) (hy : Y.Countable) :
    Measurable (fun ω => Q.enough S (raw ω) Y) := by
  have he (X : Sky) : Q.enough S X Y ↔ Q.asks Y ∧ ∀ p ∈ X, p ∉ Q.forbidden S Y := by
    simp [enough,forbidden]
  simp only [he]
  exact measurable_const.and (all_marks measurable_id (P := fun _ p => p ∉ Q.forbidden S Y)
    ((forbidden_meas hb S hy).compl.mem.comp measurable_snd))

theorem enough_prob (hb : Q.Borel) (S : Scene) (hy : Y.Countable) :
    storm {ω | Q.enough S (raw ω) Y} = Q.weight S Y := by
  by_cases h : Q.asks Y
  · have he : {ω | Q.enough S (raw ω) Y} = {ω | ∀ p ∈ raw ω, p ∉ Q.forbidden S Y} := by
      ext; simp [enough,h,forbidden]
    rw [he,no_rain (forbidden_meas hb S hy),weight,ite_eq_left h,price]
  · simp [enough,h,weight]

theorem weight_mono (hb : Q.Borel) (S : Scene) (hz : Z.Countable) (h : Y ⊆ Z) :
    Q.weight S Y ≤ Q.weight S Z := by
  rw [← enough_prob hb S hz,← enough_prob hb S (hz.mono h)]
  exact measure_mono fun _ => enough_mono h

theorem gain_prob {k} (hb : Q.Borel) (S : Scene) (x : RowT (k+1)) :
    storm {ω | Q.gain S x (raw ω)} =
      Q.weight S (range x) - Q.weight S (beforeLast x) := by
  have hr := (finite_range x).countable
  have hb' := hr.mono (show beforeLast x ⊆ range x from inter_subset_left)
  rw [← enough_prob hb S hr,← enough_prob hb S hb']
  exact measure_sdiff (fun _ => enough_mono inter_subset_left)
    (enough_meas hb S hb').setOf.nullMeasurableSet (measure_ne_top _ _)

end Task

end RsaFormal.ForceFront.Positive
