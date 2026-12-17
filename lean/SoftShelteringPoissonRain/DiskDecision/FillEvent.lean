import SoftShelteringPoissonRain.DiskDecision.FillOpen

/-! # A positive probability event prescribing the only five proposals near the origin -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


namespace Filled

def cylinder := ball 0 6 ×ˢ Ioo (0:ℝ) 5

theorem cylinder_meas : MeasurableSet cylinder :=
  (ball_meas _ _).prod measurableSet_Ioo

theorem cylinder_finite : base cylinder ≠ ⊤ :=
  (((Disk.win_compact _ _).isBounded.subset (ball_sub _ _)).prod
    (isCompact_Icc.isBounded.subset Ioo_subset_Icc_self)).measure_lt_top.ne

def pattern (v : ℝ) (q : RowT 5) (X : Sky) :=
  q ∈ layouts v ∧ ∀ p ∈ X, p ∈ cylinder → p ∈ range q

def exhibit (v : ℝ) := {ω | ∃ q, range q ⊆ raw ω ∧ pattern v q (raw ω)}

variable {v : ℝ} {q q' : RowT 5} {X : Sky}

theorem layout_time (hq : q ∈ layouts v) (i) :
    (q i).2 ∈ Ioo (i.val:ℝ) (i.val+1) := mem_univ_pi.mp hq.1.2 i

theorem layout_order (hq : q ∈ layouts v) : StrictMono (stamps q) := by
  intro i j h
  have hh : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast (show i.val+1 ≤ j.val from h)
  exact (layout_time hq i).2.trans ((hh.trans_lt (layout_time hq j).1))

theorem layout_loc (hq : q ∈ layouts v) (i) : euclid (q i).1.2 0 < 5 := by
  have hh := (show Fills v (coords 0 q) from hq.1.1).locations i
  simpa only [coords,sub_zero] using hh

theorem layout_deadline (hq : q ∈ layouts v) (i) : (q i).2 < 5 := by
  have hh : (i.val:ℝ)+1 ≤ 5 := by exact_mod_cast i.isLt
  exact (layout_time hq i).2.trans_le hh

theorem layout_in (hq : q ∈ layouts v) (i) : q i ∈ cylinder :=
  ⟨⟨mem_univ_pi.mp hq.2 i,by linarith [layout_loc hq i]⟩,
    (Nat.cast_nonneg _).trans_lt (layout_time hq i).1,layout_deadline hq i⟩

theorem pattern_range (hq : pattern v q X) (hs : range q ⊆ X) :
    range q = X ∩ cylinder :=
  Subset.antisymm (subset_inter hs (range_subset_iff.mpr (layout_in hq.1)))
    (fun _ h => hq.2 _ h.1 h.2)

theorem pattern_unique (hd : Distinct X) (hs : range q ⊆ X) (ht : range q' ⊆ X)
    (hq : pattern v q X) (hq' : pattern v q' X) : q = q' := by
  have he : range q = range q' := (pattern_range hq hs).trans (pattern_range hq' ht).symm
  have hf : range (stamps q) = range (stamps q') := by
    change range (Prod.snd ∘ q) = range (Prod.snd ∘ q')
    rw [range_comp,range_comp,he]
  have hh := ((layout_order hq.1).range_inj_of_wellFoundedLT (layout_order hq'.1)).mp hf
  exact funext fun i => hd (hs (mem_range_self i)) (ht (mem_range_self i)) (congrFun hh i)

theorem pattern_meas (v) : Measurable (fun u : RowT 5 × Sample => pattern v u.1 (raw u.2)) :=
  evidence_meas (W := fun _ => cylinder) (layouts_meas v)
    (cylinder_meas.preimage measurable_snd)

theorem exhibit_positive (hv : 0 < v) : 0 < storm (exhibit v) := by
  have hi (q : RowT 5) (X : Sky) (h : pattern v q X) : Function.Injective q :=
    fun _ _ he => (layout_order h.1).injective (congrArg Prod.snd he)
  have hh := Positive.tuples (G := Distinct) distinct_meas.mem (distinct univ)
    (pattern_meas v) hi (fun _ hd _ _ => pattern_unique hd)
  have hf : IsFiniteMeasure (base.restrict cylinder) := isFiniteMeasure_restrict.mpr cylinder_finite
  have hp : 0 < ENNReal.ofReal (exp (-base.real cylinder)) := ENNReal.ofReal_pos.mpr (exp_pos _)
  change 0 < storm {ω | ∃ q, range q ⊆ raw ω ∧ pattern v q (raw ω)}
  rw [hh]
  refine lt_of_lt_of_le (ENNReal.mul_pos hp.ne' (layouts_positive hv).ne') ?_
  rw [← setLIntegral_const,← lintegral_indicator (layouts_meas v)]
  apply lintegral_mono
  intro a
  by_cases ha : a ∈ layouts v
  · rw [indicator_of_mem ha,← Saturation.void_law base cylinder_meas]
    exact measure_mono fun _ h => ⟨ha,fun p hp hd => hp.elim id (fun e => (h p e hd).elim)⟩
  · rw [indicator_of_notMem ha]; exact bot_le

theorem exhibit_plane (v) : law plane (exhibit v) = storm (exhibit v) := by
  have hm : MeasurableSet (exhibit v) := (exists_row (pattern_meas v)).setOf
  have hh : MeasurePreserving (cut (space plane)) storm (law plane) := by
    rw [← spatial_law plane_meas]
    exact cut_law_raw _ (plane_meas.preimage measurable_fst)
  rw [← hh.measure_preimage hm.nullMeasurableSet]
  congr 1
  ext ω
  rw [mem_preimage,exhibit,mem_ofPred_eq,mem_ofPred_eq,raw_cut]
  refine ⟨fun ⟨q,hq,ha,h⟩ => ⟨q,hq.trans inter_subset_left,ha,
    fun p hp he => h p ⟨hp,he.1.1⟩ he⟩,?_⟩
  rintro ⟨q,hq,ha,h⟩
  exact ⟨q,subset_inter hq (range_subset_iff.mpr fun i => (layout_in ha i).1.1),ha,
    fun p hp => h p hp.1⟩

end Filled

end RsaFormal.ForceFront.DiskDecision
