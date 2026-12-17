import SoftShelteringPoissonRain.DiskDecision.MaterialClock
import SoftShelteringPoissonRain.DiskDecision.Tensor

/-! # A centered six-disk certificate formed strictly after a fixed early cut -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


/-- Put the six ordered labels in successive unit time intervals. -/
def sixTimes (t : ℝ) := univ.pi (fun i : Fin 6 => Ioo (t+i.val) (t+i.val+1))

theorem sixTimes_meas (t) : MeasurableSet (sixTimes t) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

variable {t : ℝ} {z : Point} {A : Set Box} {q : RowT 6}

theorem sixTimes_mass (ht : 0 ≤ t) : iidArray times 6 (sixTimes t) = 1 := by
  rw [iidArray,sixTimes,Measure.pi_pi]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [times,Measure.restrict_apply measurableSet_Ioo,
    inter_eq_self_of_subset_left (Ioo_subset_Ioi_self.trans
      (Ioi_subset_Ioi (add_nonneg ht (Nat.cast_nonneg _)))),volume_Ioo]
  simp

theorem sixTimes_bounds (hs : stamps q ∈ sixTimes t) (i) :
    (q i).2 ∈ Ioo t (t+6) := by
  have he : (q i).2 ∈ Ioo (t+i.val) (t+i.val+1) := mem_univ_pi.mp hs i
  have h : (i.val:ℝ)+1 ≤ 6 := by exact_mod_cast i.isLt
  constructor <;> linarith [he.1,he.2,Nat.cast_nonneg (α := ℝ) i.val]

theorem sixTimes_order (hs : stamps q ∈ sixTimes t) : StrictMono (Prod.snd ∘ q) := by
  intro i j h
  have hi : (q i).2 < t+i.val+1 := (mem_univ_pi.mp hs i).2
  have hj : t+j.val < (q j).2 := (mem_univ_pi.mp hs j).1
  have he : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast (show i.val+1 ≤ j.val from h)
  exact hi.trans ((show t+i.val+1 ≤ t+j.val by linarith).trans_lt hj)

def delayedRows (A : Set Box) (t : ℝ) :=
  {q | inOrder A (t+6) q ∧ stamps q ∈ sixTimes t}

theorem delayedRows_meas (ha : MeasurableSet A) (t) : MeasurableSet (delayedRows A t) :=
  (inOrder_meas ha _).inter ((sixTimes_meas _).preimage stamps_meas)

theorem delayed_volume (ha : MeasurableSet A) (ht : 0 ≤ t) :
    iidArray base 6 (delayedRows A t) = volume A := by
  let U := {x : vector 6 | (fun i => (x i).2) ∈ A ∧ ∀ i, x i ∈ plane}
  have hm : MeasurableSet U := (ha.preimage (Measurable.of_eval fun i =>
    (measurable_pi_apply i).snd)).inter
      (Measurable.forall fun i => plane_meas.mem.comp (measurable_pi_apply i)).setOf
  have he : delayedRows A t =
      (MeasurableEquiv.arrowProdEquivProdArrow Pose ℝ (Fin 6)) ⁻¹' (U ×ˢ sixTimes t) := by
    ext q
    exact ⟨fun h => ⟨⟨h.1.1,h.1.2.1⟩,h.2⟩,fun h =>
      ⟨⟨h.1.1,h.1.2,fun i => ⟨ht.trans_lt (sixTimes_bounds h.2 i).1,
        (sixTimes_bounds h.2 i).2⟩,sixTimes_order h.2⟩,h.2⟩⟩
  rw [he,(split_row 6).measure_preimage (hm.prod (sixTimes_meas _)).nullMeasurableSet,
    Measure.prod_prod,sixTimes_mass ht,mul_one]
  exact spatial_poses ha

def delayedSix (A : Set Box) (z : Point) (t : ℝ) := {x : Sample |
  ∃ q, range q ⊆ raw x ∧ Pocket.before A z (t+6) q (raw x) ∧ stamps q ∈ sixTimes t}

theorem delayedSix_meas (ha : MeasurableSet A) (z t) : MeasurableSet (delayedSix A z t) :=
  (exists_row (P := fun q X => Pocket.before A z (t+6) q X ∧ stamps q ∈ sixTimes t)
    ((before_meas ha _ _).and ((sixTimes_meas t).mem.comp (stamps_meas.comp measurable_fst)))).setOf

theorem delayed_law (ha : MeasurableSet A) (hc : contained A z) (ht : 0 ≤ t) :
    law plane (delayedSix A z t) = ENNReal.ofReal (exp (-(9*π*(t+6)))) * volume A := by
  let P := fun q X => Pocket.before A z (t+6) q X ∧ stamps q ∈ sixTimes t
  have hm : Measurable (fun u : RowT 6 × Sample => P u.1 (raw u.2)) :=
    (before_meas ha _ _).and ((sixTimes_meas t).mem.comp (stamps_meas.comp measurable_fst))
  have he := tuples (G := Distinct) distinct_meas.mem (distinct univ) hm
    (fun q _ h _ _ e => h.1.1.2.2.2.injective (congrArg Prod.snd e))
    (fun _ hd _ _ hx hy h h' => ordered_unique hc hd _ _ hx hy h.1 h'.1)
  have hx (q) : storm {ω | P q (range q ∪ raw ω)} = (delayedRows A t).indicator
      (fun _ => ENNReal.ofReal (exp (-(9*π*(t+6))))) q := by
    by_cases h : stamps q ∈ sixTimes t
    · simpa [P,h,delayedRows,indicator] using
        no_extra (A := A) q z (show 0 < t+6 by linarith)
    · simp [P,h,delayedRows,indicator]
  simp_rw [hx] at he
  rw [lintegral_indicator (delayedRows_meas ha _),setLIntegral_const,delayed_volume ha ht] at he
  rw [plane_law]
  exact he

theorem delayed_prefix (ha : MeasurableSet A) (hc : contained A z) (ht : 0 ≤ t) :
    old plane (t+6) (delayedSix A z t) = ENNReal.ofReal (exp (-(9*π*(t+6)))) * volume A := by
  have he : cut (Saturation.earlier (t+6)) ⁻¹' delayedSix A z t = delayedSix A z t := by
    ext x
    simp only [mem_preimage,delayedSix,raw_cut,mem_ofPred_eq]
    have hs : cylinder z (t+6) ⊆ Saturation.earlier (t+6) := fun _ h => h.2.2
    exact ⟨fun ⟨q,hq,⟨hd,he⟩,hu⟩ =>
      ⟨q,hq.trans inter_subset_left,⟨hd,fun _ h => he ⟨⟨h.1,hs h.2⟩,h.2⟩⟩,hu⟩,
      fun ⟨q,hq,⟨hd,he⟩,hu⟩ =>
        ⟨q,subset_inter hq ((row_inside hc hd).trans hs),⟨hd,fun _ h => he ⟨h.1.1,h.2⟩⟩,hu⟩⟩
  rw [← (cut_law_raw (intensity plane) (earlier_meas (t+6))).measure_preimage
    (delayedSix_meas ha z t).nullMeasurableSet,he]
  exact delayed_law ha hc ht

end RsaFormal.ForceFront.DiskDecision
