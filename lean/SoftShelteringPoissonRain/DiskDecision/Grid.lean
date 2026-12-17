import SoftShelteringPoissonRain.DiskDecision.Gap

/-! # Charging each deterministic slot against its own prefix law -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {z : Point} {s b T : ℝ}

/-- The Boolean selects the first decision clock (true) or the older clock
which waits for an actual hit or zero remaining target volume (false). -/
def test (z : Point) (deciding : Bool) (X : Sky) : Prop :=
  if deciding then seen (arena z) X ∈ (query z).A
  else 0 < (query z).v (seen (arena z) X)

def tail (z : Point) (d : Bool) (T : ℝ) :=
  {ω | test z d (past T (raw ω))}

@[simp] theorem tail_true (z T) : tail z true T = pending z T := rfl
@[simp] theorem tail_false (z T) : tail z false T = liveAt z T := rfl

theorem test_meas (z d) : MeasurableSet {x | test z d (raw x)} := by
  cases d
  · exact seen_meas (arena z) (B := {Y | 0 < (query z).v Y})
      (measurableSet_lt measurable_const (query z).v_meas)
  · exact seen_meas (arena z) (query z).A_meas

theorem tail_anti (z d) :
    ∀ᵐ ω ∂law plane, ∀ s T : ℝ, 0 ≤ s → s ≤ T → ω ∈ tail z d T → ω ∈ tail z d s := by
  cases d
  · filter_upwards [regular (arena z) plane_meas] with ω hr
    intro s T _ hst h
    exact lt_of_lt_of_le h ((query z).v_anti (seen_mono hr hst))
  · exact (pending_antitone z).mono fun _ h s T hs ht => (h s T hs ht).1

def silent (z : Point) (d : Bool) (s b : ℝ) :=
  {ω | ω ∈ tail z d s ∧ vacant (field z (past s (raw ω))) s (s+b) (raw ω)}

def splitTest (z : Point) (d : Bool) (s b : ℝ) :=
  {v : Sample × Sample | test z d (raw v.1) ∧ vacant (field z (raw v.1)) s (s+b) (raw v.2)}

theorem splitTest_meas (z d s b) : MeasurableSet (splitTest z d s b) :=
  ((test_meas z d).preimage measurable_fst).inter (all_marks measurable_snd
    (P := fun v p => p ∉ field z (raw v.1) ×ˢ Ioo s (s+b))
    (((field_joint z).mem.comp (measurable_fst.fst.prodMk measurable_snd.fst)).and
      (measurableSet_Ioo.mem.comp measurable_snd.snd)).not).setOf

theorem splitTest_eq (z d s b) :
    separate (Saturation.earlier s) ⁻¹' splitTest z d s b = silent z d s b := by
  ext ω
  simp only [mem_preimage,splitTest,separate,raw_cut,silent,tail,past,mem_ofPred_eq]
  refine and_congr_right fun _ => ?_
  exact ⟨fun h p hp hv => h p ⟨hp,(show s < p.2 from hv.2.1).not_gt⟩ hv,
    fun h p hp => h p hp.1⟩

def price (z : Point) (d : Bool) (b : ℝ) (X : Sky) :=
  if test z d X then exp (-(poseMeasure.real (field z X) * b)) else 0

theorem price_meas (z d b) : Measurable (fun x => price z d b (raw x)) :=
  Measurable.ite (test_meas z d) (((area_meas z).mul_const _).neg.exp) measurable_const

theorem price_bounds (z d) (hb : 0 ≤ b) (X) : price z d b X ∈ Icc (0:ℝ) 1 := by
  unfold price
  split
  · exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg measureReal_nonneg hb))⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem deterministic_slot (z d) (hs : 0 ≤ s) (hb : 0 ≤ b) :
    (law plane).real (silent z d s b) =
      ∫ x, price z d b (raw x) ∂old plane s := by
  have hm := splitTest_meas z d s b
  rw [← splitTest_eq,measureReal_def,
    (separate_law _ (earlier_meas s)).measure_preimage hm.nullMeasurableSet,
    Measure.prod_apply hm,← integral_toReal (measurable_measure_prodMk_left hm).aemeasurable
      (Eventually.of_forall fun _ => measure_lt_top _ _)]
  apply integral_congr_ae
  filter_upwards with x
  change (fresh plane s).real (Prod.mk x ⁻¹' splitTest z d s b) = _
  by_cases h : test z d (raw x)
  · have hB : Bornology.IsBounded (field z (raw x)) :=
      (Disk.win_compact _ _).isBounded.subset (sdiff_subset.trans (ball_sub _ _))
    have he : Prod.mk x ⁻¹' splitTest z d s b =
        {y | vacant (field z (raw x)) s (s+b) (raw y)} := by
      ext y
      exact and_iff_right h
    rw [he,price,ite_eq_left h,measureReal_def]
    unfold vacant
    rw [future_void (field_meas z _) hB (fun _ h => h.1.1) hs hb,
      ENNReal.toReal_ofReal (exp_pos _).le]
  · simp [price,splitTest,preimage,h]

theorem long_gap (z : Point) (d : Bool) (hT : 0 ≤ T) :
    (law plane).real (tail z d T) ≤
      ∑ i : Fin 257, ∫ x, price z d (T/257) (raw x) ∂old plane (start i (T/257)) := by
  let b := T/257
  have hb : 0 ≤ b := by unfold b; positivity
  let E := fun i : Fin 257 => silent z d (start i b) b
  have he : tail z d T ≤ᵐ[law plane] ⋃ i, E i := by
    filter_upwards [regular (arena z) plane_meas,tail_anti z d] with ω hr ha ht
    obtain ⟨i,hi⟩ := empty_slot hr hb
    obtain ⟨hs,hs'⟩ := start_bounds i hb
    have ht' : start i b ≤ T := by unfold b at *; linarith
    exact mem_iUnion.mpr ⟨i,ha _ _ hs ht' ht,no_newcomer hr hi⟩
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae he)).trans
    ((measureReal_iUnion_fintype_le E).trans_eq (Finset.sum_congr rfl fun i _ => ?_))
  exact deterministic_slot z d (start_bounds i hb).1 hb

end RsaFormal.ForceFront.DiskDecision
