import SoftShelteringPoissonRain.DiskDecision.FillEvent
import SoftShelteringPoissonRain.DiskDecision.LateMoment

/-! # The two cutoff events differ with positive probability even for an arbitrarily small band -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


namespace Filled

variable {v : ℝ} {q : RowT 5} {X : Sky}

theorem pattern_accepted (hr : RegularRain (arena 0) plane X) (hs : range q ⊆ X)
    (h : pattern v q X) (i) : q i ∈ winnersAt (arena 0) X := by
  have hu := hs (mem_range_self i)
  refine ⟨hu,(decision hr.1 hu).mpr ?_⟩
  intro p hp ht _
  have hd := (Disk.collision (S := arena 0) rfl _ _).mp ht.2
  have hh : p ∈ cylinder := by
    refine ⟨⟨(hr.2.2 hp).1,(euclid_tri _ (q i).1.2 _).trans_lt ?_⟩,
      (hr.2.2 hp).2,ht.1.trans (layout_deadline h.1 i)⟩
    rw [euclid_sym p.1.2]
    linarith [layout_loc h.1 i]
  obtain ⟨j,rfl⟩ := h.2 _ hp hh
  have hn : i ≠ j := by rintro rfl; exact lt_irrefl _ ht.1
  have he := (show Fills v (coords 0 q) from h.1.1.1).clear _ _ hn
  rw [coords,coords,dist_shift] at he
  exact hd.not_ge he.le

def pick : Fin 4 → Fin 5 := ![0,1,2,4]

theorem pick_anchor (i : Fin 3) : pick i.castSucc = face i := by fin_cases i <;> rfl

theorem pick_positions (q : RowT 5) : DiskDecision.anchors (q ∘ pick) = coords 0 q ∘ face := by
  funext i; simp [DiskDecision.anchors,corners,coords,pick_anchor]

theorem before_fill (i : Fin 3) : face i < 3 := by
  change i.val < 3
  exact i.isLt

theorem pattern_empty (hr : RegularRain (arena 0) plane X) (h : pattern v q X)
    (i : Fin 3) (p) (hp : p ∈ winnersAt (arena 0) X) (ht : p.2 ≤ (q (face i)).2) :
    shellRadius (coords 0 q) ≤ euclid (pole face (coords 0 q)) p.1.2 := by
  have hf : Fills v (coords 0 q) := h.1.1.1
  by_contra! hn
  have hh : p ∈ cylinder := by
    refine ⟨⟨(hr.2.2 hp.1).1,(euclid_tri _ (pole face (coords 0 q)) _).trans_lt ?_⟩,
      (hr.2.2 hp.1).2,ht.trans_lt (layout_deadline h.1 _)⟩
    rw [euclid_sym p.1.2]
    linarith [hf.center,(lt_min_iff.mp hf.band).2]
  obtain ⟨j,rfl⟩ := h.2 _ hp.1 hh
  have hj := lt_of_le_of_lt ((layout_order h.1).le_iff_le.mp ht) (before_fill i)
  let k : Fin 3 := ⟨j.val,hj⟩
  have he : face k = j := rfl
  obtain ⟨w,hw,_⟩ := hf.anchors
  have hu := hw.radial k
  rw [Function.comp_apply,he,coords,sub_zero] at hu
  exact hn.ne hu

theorem pattern_cutoffs (hr : RegularRain (arena 0) plane X) (hs : range q ⊆ X)
    (h : pattern v q X) :
    circles false 0 v (q ∘ pick) X ∧ ¬ circles true 0 v (q ∘ pick) X ∧
    (∀ i : Fin 3, (q (face i)).2 < (q 3).2) ∧ (q 3).2 < (q 4).2 ∧
    q 3 ∈ winnersAt (arena 0) X ∧ euclid (centerOf (anchors (q ∘ pick))) (q 3).1.2 < 1 ∧
    1 < sizeOfCircle (anchors (q ∘ pick)) ∧
    ∃ w, Support (centerOf (anchors (q ∘ pick))) (sizeOfCircle (anchors (q ∘ pick)))
      (anchors (q ∘ pick)) w ∧ ∀ i, 0 < w i := by
  have hf : Fills v (coords 0 q) := h.1.1.1
  have hw := pattern_accepted hr hs h
  obtain ⟨w,ha,hb⟩ := hf.anchors
  have h₁ (i) : (q (face i)).2 < (q 3).2 := layout_order h.1 (before_fill i)
  have h₂ : (q 3).2 < (q 4).2 := layout_order h.1 (by decide : (3:Fin 5) < 4)
  have he := hf.enters
  rw [coords,sub_zero] at he
  have hd := hf.leaves
  rw [coords,sub_zero] at hd
  rw [pick_positions,ha.sizeOfCircle_eq,ha.centerOf_eq]
  refine ⟨⟨⟨fun j => hw _,?_,?_,?_,?_,?_⟩,?_⟩,?_,h₁,h₂,hw 3,he,hf.large,w,ha,hb⟩
  · intro i
    rw [Function.comp_apply,pick_anchor]
    exact (h₁ i).le.trans h₂.le
  · rw [pick_positions]
    exact ha.supported ⟨by linarith [hf.large],(lt_min_iff.mp hf.band).2.le⟩
  · rw [pick_positions,ha.sizeOfCircle_eq,abs_of_pos (sub_pos.mpr hf.large)]
    linarith [(lt_min_iff.mp hf.band).1]
  · rw [pick_positions,ha.centerOf_eq]; linarith [hf.center]
  · rw [pick_positions,ha.sizeOfCircle_eq,ha.centerOf_eq]
    exact ⟨hd.1.le,hd.2.le⟩
  · intro i
    rw [vacantThrough,pick_positions,ha.sizeOfCircle_eq,ha.centerOf_eq,
      Function.comp_apply,pick_anchor]
    exact pattern_empty hr h i
  · intro hc
    have hh := hc.2 0 (q 3) (hw 3) h₂.le
    rw [pick_positions,ha.sizeOfCircle_eq,ha.centerOf_eq] at hh
    linarith [hf.large]

end Filled

def differentCutoffs (v : ℝ) := {ω | ∃ q, range q ⊆ raw ω ∧
  circles false 0 v q (raw ω) ∧ ¬ circles true 0 v q (raw ω)}

theorem differentCutoffs_meas (v) : MeasurableSet (differentCutoffs v) :=
  (exists_row (P := fun q X => circles false 0 v q X ∧ ¬ circles true 0 v q X)
    (Measurable.and (circles_meas false 0 v) (Measurable.not (circles_meas true 0 v)))).setOf

/-- Each band has a positive-probability event separating the two
cutoff rules. The last-label proof of the upper bound allows this event. -/
theorem cutoffs_differ {v : ℝ} (hv : 0 < v) : 0 < law plane (differentCutoffs v) := by
  have hp := (Filled.exhibit_positive hv).trans_eq (Filled.exhibit_plane v).symm
  refine hp.trans_le (measure_mono_ae ?_)
  filter_upwards [regular (arena 0) plane_meas] with ω hr
  rintro ⟨q,hq,h⟩
  have ht := Filled.pattern_cutoffs hr hq h
  exact ⟨q ∘ Filled.pick,range_comp_subset_range _ _ |>.trans hq,ht.1,ht.2.1⟩

theorem cutoff_count_le (v : ℝ) :
    number (circles true 0 v) + law plane (differentCutoffs v) ≤ number (circles false 0 v) := by
  unfold number average
  rw [← lintegral_indicator_one (differentCutoffs_meas v),
    ← lintegral_add_left (number_meas (circles_meas true 0 v))]
  apply lintegral_mono_ae
  filter_upwards [regular (arena 0) plane_meas] with ω hr
  have hl : keys (circles true 0 v) id (raw ω) ⊆ keys (circles false 0 v) id (raw ω) :=
    Set.image_mono fun _ h => ⟨h.1,circles_stronger h.2⟩
  have hf := keys_finite hr (circles_local false 0 v) id
  rw [tally_count hr (circles_local _ _ _),tally_count hr (circles_local _ _ _)]
  by_cases h : ω ∈ differentCutoffs v
  · rw [indicator_of_mem h,Pi.one_apply]
    obtain ⟨q,hq,ha,hb⟩ := h
    have he := (ssubset_iff_of_subset hl).mpr
      ⟨q,⟨q,⟨hq,ha⟩,rfl⟩,by rintro ⟨a,⟨_,hu⟩,rfl⟩; exact hb hu⟩
    exact_mod_cast Nat.lt_iff_add_one_le.mp (Set.ncard_lt_ncard he hf)
  · rw [indicator_of_notMem h,add_zero]
    exact_mod_cast Set.ncard_le_ncard hl hf

theorem cutoff_counts_differ {v : ℝ} (hv : 0 < v) :
    number (circles true 0 v) < number (circles false 0 v) := by
  obtain ⟨C,hC,h⟩ := circle_moment true
  have hm := number_le (circles_local true 0 v) (t := lastTime) (fun _ _ _ => ⟨3,rfl⟩)
  have hf := ne_top_of_le_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top)
    (hm.trans (h v hv.le 0))
  exact (ENNReal.lt_add_right hf (cutoffs_differ hv).ne').trans_le (cutoff_count_le v)

end RsaFormal.ForceFront.DiskDecision
