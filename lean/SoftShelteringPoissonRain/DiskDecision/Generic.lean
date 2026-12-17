import SoftShelteringPoissonRain.DiskDecision.Tensor

/-! # No tangency between different proposals anywhere in the full spacetime rain -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

def genericTable (X : Sky) := ∀ p ∈ X, ∀ q ∈ X, euclid p.1.2 q.1.2 ≠ 1

theorem generic_marks : ∀ᵐ ω ∂storm, genericTable (raw ω) := by
  let P (k : ℕ) (x : RowT 1) (X : Sky) :=
    x 0 ∈ box k ∧ ∃ q ∈ X, euclid q.1.2 (x 0).1.2 = 1
  have hm (k) : Measurable (fun z : RowT 1 × Sample => P k z.1 (raw z.2)) := by
    have hf : Measurable (fun z : (RowT 1 × Sample) × Atom =>
        euclid z.2.1.2 (z.1.1 0).1.2) := (dist_cont (X := Point × Point) continuous_fst continuous_snd).measurable.comp
          (measurable_snd.fst.snd.prodMk (((measurable_pi_apply _).comp measurable_fst.fst).fst.snd))
    exact ((box_meas _).mem.comp ((measurable_pi_apply 0).comp measurable_fst)).and
      (search measurable_snd (P := fun (z : RowT 1 × Sample) q => euclid q.1.2 (z.1 0).1.2 = 1)
        (measurableSet_eq_fun hf measurable_const).mem)
  have hn (k : ℕ) : ∀ᵐ ω ∂storm, ¬ ∃ x, range x ⊆ raw ω ∧ P k x (raw ω) := by
    apply (measure_eq_zero_iff_ae_notMem (s := {ω | ∃ x, range x ⊆ raw ω ∧ P k x (raw ω)})).mp
    apply le_bot_iff.mp
    refine (tuples_le (hm k) (fun _ _ _ _ _ _ => Subsingleton.elim _ _)
      (D := box k) Metric.isBounded_closedBall (fun x _ h =>
        range_subset_iff.mpr fun i => by rw [Subsingleton.elim i 0]; exact h.1)).trans ?_
    apply le_bot_iff.mpr
    refine (lintegral_congr (g := fun _ => 0) fun x => ?_).trans lintegral_zero
    rw [measure_eq_zero_iff_ae_notMem]
    have hs : MeasurableSet {p : Pose | euclid p.2 (x 0).1.2 = 1} :=
      measurableSet_eq_fun ((euclid_cont _).comp continuous_snd).measurable measurable_const
    filter_upwards [no_hits_null base Measure.restrict_le_self hs (Disk.tangent_null _ _)] with ω h
    rintro ⟨_,q,hq,he⟩
    rcases hq with ⟨i,rfl⟩|hq
    · rw [Subsingleton.elim i 0,zero_dist] at he; norm_num at he
    · exact h q hq he
  filter_upwards [ae_all_iff.mpr hn] with ω hw
  intro p hp q hq he
  obtain ⟨k,hk⟩ := in_box q
  exact hw k ⟨fun _ => q,range_subset_iff.mpr fun _ => hq,hk,p,hp,he⟩

theorem dist_shift (a b z : Point) : euclid (a-z) (b-z) = euclid a b := by
  rw [← len_sub,sub_sub_sub_cancel_right,len_sub]

theorem add_shift (a b z : Point) : euclid (a+z) (b+z) = euclid a b := by
  rw [← len_sub,add_sub_add_right_eq_sub,len_sub]

theorem pose_shift (a b z : Point) : euclid a (b+z) = euclid (a-z) b := by
  rw [← dist_shift a (b+z) z,add_sub_cancel_right]

def separatedTable {ι} (x : Table ι) := ∀ i j, i ≠ j → 1 < euclid (x i) (x j)

theorem strict_sites {n} {q : RowT n} {X : Sky} {z : Point}
    (h : RegularRain (arena z) plane X) (hg : genericTable X)
    (hw : ∀ i, q i ∈ winnersAt (arena z) X) (hi : Function.Injective q) :
    separatedTable (coords z q) := by
  intro i j hn
  unfold coords
  rw [dist_shift]
  exact lt_of_le_of_ne (le_of_not_gt fun he => winners_compatible h.1 h.2.1
    (hw i) (hw j) (hi.ne hn) ((Disk.collision rfl _ _).mpr he))
    (hg _ (hw i).1 _ (hw j).1).symm

end RsaFormal.ForceFront.DiskDecision
