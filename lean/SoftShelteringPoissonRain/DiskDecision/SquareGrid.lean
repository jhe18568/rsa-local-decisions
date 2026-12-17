import SoftShelteringPoissonRain.DiskDecision.SquareField

/-! # A common silent slot for the full enlarged square -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


def slotCount := capacityAt 0 + 1
abbrev Slot := Fin slotCount

def beginAt (i : Slot) (b : ℝ) := (i.val : ℝ) * b

theorem slotCount_pos : (0:ℝ) < slotCount := by unfold slotCount; positivity

variable {s b T : ℝ} {X : Sky}

theorem beginAt_bounds (i : Slot) (ht : 0 ≤ T) :
    beginAt i (T/slotCount) ∈ Icc (0:ℝ) T := by
  have hp := slotCount_pos
  refine ⟨by unfold beginAt; positivity,?_⟩
  have he : (i.val:ℝ) ≤ slotCount := by exact_mod_cast i.isLt.le
  exact (mul_le_mul_of_nonneg_right he (show (0:ℝ) ≤ T/slotCount by positivity)).trans_eq
    (mul_div_cancel₀ _ hp.ne')

theorem square_pack {n : ℕ} (hr : RegularRain (arena 0) plane X)
    {q : RowT n} (hi : Function.Injective q)
    (hw : ∀ i, q i ∈ winnersAt (arena 0) X) (ha : ∀ i, (q i).1.2 ∈ padded 7) :
    n < slotCount := by
  have he := halo_cap (s := Finset.univ) hr hi hw fun i _ =>
    seven_in (hr.2.2 (hw i).1).1 (ha i)
  rw [Finset.card_univ,Fintype.card_fin] at he
  exact Nat.lt_succ_of_le he

theorem square_silent (hr : RegularRain (arena 0) plane X) (hb : 0 ≤ b) :
    ∃ i : Slot, ∀ p ∈ winnersAt (arena 0) X, p.1.2 ∈ padded 7 →
      p.2 ∉ Ico (beginAt i b) (beginAt i b+b) := by
  by_contra! hn
  choose q hw ha ht using hn
  have hlt (i j : Slot) (h : i < j) : (q i).2 < (q j).2 := by
    have he : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast (show i.val+1 ≤ j.val from h)
    refine (ht i).2.trans_le (le_trans ?_ (ht j).1)
    rw [beginAt,beginAt,← add_one_mul]
    exact mul_le_mul_of_nonneg_right he hb
  have hi : Function.Injective q := by
    intro i j he
    exact le_antisymm (le_of_not_gt fun h => (hlt j i h).ne (by rw [he]))
      (le_of_not_gt fun h => (hlt i j h).ne (by rw [he]))
  exact lt_irrefl _ (square_pack hr hi hw ha)

theorem square_void (hr : RegularRain (arena 0) plane X)
    (hn : ∀ p ∈ winnersAt (arena 0) X, p.1.2 ∈ padded 7 → p.2 ∉ Ico s (s+b)) :
    vacant (squareField (past s X)) s (s+b) X := by
  rintro p hp ⟨⟨_,hs,hf⟩,ht,he⟩
  apply hn p _ (within_seven hs (by rw [zero_dist]; norm_num)) ⟨ht.le,he⟩
  refine ⟨hp,(decision hr.1 hp).mpr fun q hq hu hw => ?_⟩
  have hc := (Disk.collision (S := arena 0) rfl _ _).mp hu.2
  have hlt : q.2 < s := lt_of_not_ge fun hl =>
    hn q ⟨hq,hw⟩ (within_seven hs hc) ⟨hl,hu.1.trans he⟩
  have hw' : q ∈ winnersAt (arena 0) (past s X) := by
    rw [winners_past hr.1]; exact ⟨⟨hq,hw⟩,hlt⟩
  exact (hf _ ⟨q,hw',rfl⟩).not_ge hc.le

def intervalEvent (u : Point) (d : Bool) (s b : ℝ) := {ω |
  ω ∈ tail u d s ∧ vacant (squareField (past s (raw ω))) s (s+b) (raw ω)}

def independentInterval (u : Point) (d : Bool) (s b : ℝ) :=
  {w : Sample × Sample | test u d (raw w.1) ∧
    vacant (squareField (raw w.1)) s (s+b) (raw w.2)}

theorem independentInterval_meas (u d s b) : MeasurableSet (independentInterval u d s b) :=
  ((test_meas u d).preimage measurable_fst).inter (all_marks measurable_snd
    (P := fun v p => p ∉ squareField (raw v.1) ×ˢ Ioo s (s+b))
    ((squareField_joint.mem.comp (measurable_fst.fst.prodMk measurable_snd.fst)).and
      (measurableSet_Ioo.mem.comp measurable_snd.snd)).not).setOf

theorem interval_split (u d s b) :
    separate (Saturation.earlier s) ⁻¹' independentInterval u d s b = intervalEvent u d s b := by
  ext ω
  simp only [mem_preimage,independentInterval,separate,raw_cut,intervalEvent,tail,past,mem_ofPred_eq]
  refine and_congr_right fun _ => ?_
  exact ⟨fun h p hp hv => h p ⟨hp,(show s < p.2 from hv.2.1).not_gt⟩ hv,
    fun h p hp => h p hp.1⟩

def slabPrice (d : Bool) (s b : ℝ) (u : Point) (x : Sample) :=
  if checkAt d s u (raw x) then ENNReal.ofReal (exp (-(squareMass (raw x)*b))) else 0

theorem slabPrice_joint (d s b) :
    Measurable (Function.uncurry (slabPrice d s b)) :=
  Measurable.ite (checkAt_joint d s)
    ((((squareMass_meas.comp measurable_snd).mul_const _).neg.exp).ennreal_ofReal)
    measurable_const

theorem interval_price (u d) (hs : 0 ≤ s) (hb : 0 ≤ b) :
    law plane (intervalEvent u d s b) = ∫⁻ x, slabPrice d s b u x ∂old plane s := by
  have hm := independentInterval_meas u d s b
  rw [← interval_split,(separate_law _ (earlier_meas s)).measure_preimage hm.nullMeasurableSet,
    Measure.prod_apply hm]
  apply lintegral_congr_ae
  filter_upwards [old_regular (arena 0) plane_meas s,old_support plane s] with x hr ho
  change fresh plane s (Prod.mk x ⁻¹' independentInterval u d s b) = _
  by_cases h : test u d (raw x)
  · have he : Prod.mk x ⁻¹' independentInterval u d s b =
        {y | vacant (squareField (raw x)) s (s+b) (raw y)} := by
      ext y; exact and_iff_right h
    rw [he,slabPrice,ite_eq_left ((checkAt_eq d u hs ho hr).mpr h)]
    have ha : MeasurableSet (squareField (raw x)) :=
      squareField_joint.preimage (measurable_prodMk_left (x := x))
    exact (future_void ha (squareField_bounded _) (show _ ⊆ plane from fun _ hh => ⟨hh.1,trivial⟩)
      hs hb).trans (by rw [squareField_mass])
  · have hn := mt (checkAt_eq d u hs ho hr).mp h
    simp [slabPrice,independentInterval,preimage,h,hn]

theorem square_grid (u : Point) (d : Bool) (ht : 0 ≤ T) :
    let b := T/slotCount
    law plane (tail u d T) ≤
      ∑ i, ∫⁻ x, slabPrice d (beginAt i b) b u x ∂old plane (beginAt i b) := by
  let b := T/slotCount
  have hb : 0 ≤ b := div_nonneg ht slotCount_pos.le
  let E := fun i => intervalEvent u d (beginAt i b) b
  have he : tail u d T ≤ᵐ[law plane] ⋃ i, E i := by
    filter_upwards [regular (arena 0) plane_meas,tail_anti u d] with ω hr ha hh
    obtain ⟨i,hi⟩ := square_silent hr hb
    obtain ⟨hl,hu⟩ := beginAt_bounds i ht
    exact mem_iUnion.mpr ⟨i,ha _ T hl hu hh,square_void hr hi⟩
  exact (measure_mono_ae he).trans ((measure_iUnion_fintype_le _ E).trans_eq
    (Finset.sum_congr rfl fun i _ => interval_price u d (beginAt_bounds i ht).1 hb))

end RsaFormal.ForceFront.DiskDecision
