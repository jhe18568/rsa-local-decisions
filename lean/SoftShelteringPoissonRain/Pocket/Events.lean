import SoftShelteringPoissonRain.Pocket.Both

/-! # The two observable waiting events and a product comparison using the same rain -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {z : Point} {t T : ℝ} {X Y : Sky} {a : Box}

def result (z : Point) (t T : ℝ) (cross : Bool) (X : Sky) :=
  if cross then snapshot z T X ∈ (query z).A
  else snapshot z t X ∈ (query z).G ∧ snapshot z T X ∉ (query z).I

def outcome (z : Point) (t T : ℝ) (cross : Bool) :=
  {ω | result z t T cross (raw ω)}

theorem result_meas (z t T cross) : MeasurableSet (outcome z t T cross) := by
  cases cross
  · exact (promised_meas z t).inter
      (snapshot_meas z T (query z).I_meas).compl
  · exact pending_meas z T

theorem result_false (z : Point) (t : ℝ) (hT : 0 ≤ T) :
    law plane (outcome z t T false) = law plane (joint z t T) := by
  apply measure_congr
  filter_upwards [tau_event z hT] with ω hw
  exact propext (and_congr_right fun _ => (iff_of_eq hw).symm)

theorem result_true (z : Point) (t T : ℝ) :
    law plane (outcome z t T true) = law plane (pending z T) := rfl

theorem ensure (h : Fits z a) (cross : Bool) (hc : origin a ∈ region z cross (gap a))
    (hr : RegularRain (arena z) plane (X ∪ Y))
    (ho : Ordered t X Y) (hi : present a (seen (arena z) X)) (hw : waiting a (seen (arena z) X))
    (ht : t ≤ T) (hh : quiet a T Y) : result z t T cross (X ∪ Y) := by
  cases cross
  · refine ⟨?_,(center_first h hc hr ho hi hw ht).mp hh⟩
    rw [snapshot,ho.past_eq]
    exact centered h hc (seen_legal (hr.sub subset_union_left)) hi hw
  · exact (cross_first h hc hr ho hi hw ht).mp hh

theorem reverse_ae (z : Point) (t : ℝ) :
    ∀ᵐ y ∂fresh plane t, ∀ᵐ x ∂old plane t,
      RegularRain (arena z) plane (raw x ∪ raw y) := by
  have he := recombine_ae (intensity plane) (earlier_meas t).compl
    (P := RegularRain (arena z) plane) (regular_meas _ plane_meas) (regular _ plane_meas)
  simp only [compl_compl,raw_paste] at he
  exact he.mono fun _ hy => hy.mono fun _ hx => by rwa [union_comm]

def joined (z : Point) (t T : ℝ) (cross : Bool) :=
  {v : Sample × Sample | result z t T cross (raw v.1 ∪ raw v.2)}

theorem joined_law (z t T cross) :
    law plane (outcome z t T cross) =
      ∫⁻ y, old plane t {x | result z t T cross (raw x ∪ raw y)} ∂fresh plane t := by
  have hm : MeasurableSet (joined z t T cross) :=
    (union_meas (P := result z t T cross) (result_meas z t T cross).mem).setOf
  have he : separate (earlier t) ⁻¹' joined z t T cross = outcome z t T cross := by
    ext ω
    exact iff_of_eq (congrArg (result z t T cross) ((raw_paste _ _).symm.trans
      (paste_separate (earlier t) ω)))
  rw [← he,(separate_law (intensity plane) (earlier_meas t)).measure_preimage
    hm.nullMeasurableSet,Measure.prod_apply_symm hm]
  rfl

theorem hole_joint :
    Measurable (fun w : Box × Atom => w.2.1 ∈ hole w.1) := by
  have hc : Continuous (fun x : Point × Point => euclid x.1 x.2) := by
    let f := Complex.equivRealProdCLM.toHomeomorph.symm
    exact (f.continuous.comp continuous_fst).dist (f.continuous.comp continuous_snd)
  have hh : Measurable (fun w : Box × Atom => euclid w.2.1.2 (origin w.1)) :=
    hc.measurable.comp (measurable_snd.fst.snd.prodMk ((measurable_pi_apply 0).comp measurable_fst))
  have hg : Measurable gap := (measurable_pi_apply 1).fst
  have hx (i : Fin 6) : Measurable (fun w : Box × Atom => euclid w.2.1.2 (layout w.1 i)) :=
    hc.measurable.comp (measurable_snd.fst.snd.prodMk
      (((measurable_pi_apply i).comp layout_cont.measurable).comp measurable_fst))
  exact ((plane_meas.mem.comp measurable_snd.fst).and
    (measurableSet_lt hh (measurable_const.mul (hg.comp measurable_fst))).mem).and
      (Measurable.forall fun i => (measurableSet_le measurable_const (hx i)).mem)

theorem quiet_meas (T : ℝ) :
    Measurable (fun w : Box × Sample => quiet w.1 T (raw w.2)) :=
  all_marks measurable_snd (P := fun w p => p.2 < T → p.1 ∉ hole w.1)
    ((measurableSet_lt measurable_snd.snd measurable_const).mem.imp
      (hole_joint.comp (measurable_fst.fst.prodMk measurable_snd)).not)

theorem quiet_law (h : Valid a) (ht : 0 ≤ t) (hT : t ≤ T) :
    fresh plane t {y | quiet a T (raw y)} = noArrival (size a) (T-t) := by
  refine (measure_congr ?_).trans (wait_tail h ht (sub_nonneg.mpr hT))
  filter_upwards [first_exists h ht,fresh_strict plane t] with y hy hs
  obtain ⟨p,hp⟩ := hy
  apply propext
  rw [hp.quiet_iff,hp.wait_eq (hs _ hp.1),sub_le_sub_iff_right]

end RsaFormal.ForceFront.Pocket
