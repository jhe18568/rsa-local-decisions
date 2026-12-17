import SoftShelteringPoissonRain.Rods.Sides

/-! # A positive-probability slab can realize either a hit or the two exterior barriers -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {n : ℕ} {z t a b : ℝ} {X Y : Sky}

def room (z t : ℝ) := strip (z-3) (z+2) ×ˢ Ioo t (t+1)

def schedule (A : Fin n → Sky) (X : Sky) := ∃ x : RowT n, range x = X ∧ ∀ i, x i ∈ A i

theorem schedule_meas {A : Fin n → Sky} (hm : ∀ i, MeasurableSet (A i)) :
    MeasurableSet {ω | schedule A (raw ω)} := by
  have hh (ω : Sample) : schedule A (raw ω) ↔
      ∃ x : RowT n, range x ⊆ raw ω ∧ (∀ p ∈ raw ω, ∃ i, x i = p) ∧ ∀ i, x i ∈ A i :=
    ⟨fun ⟨x,h,h'⟩ => ⟨x,h.subset,fun _ hp => h.symm.subset hp,h'⟩,
      fun ⟨x,h,h',he⟩ => ⟨x,Subset.antisymm h (fun p hp => h' p hp),he⟩⟩
  simp only [hh]
  have hs := all_marks (E := RowT n × Sample) measurable_snd
    (P := fun v p => ∃ i, v.1 i = p) (Measurable.exists fun i =>
      (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst.fst) measurable_snd).mem)
  exact (exists_row (P := fun x Y => (∀ p ∈ Y, ∃ i, x i = p) ∧ ∀ i, x i ∈ A i)
    (hs.and (Measurable.forall fun i =>
      (hm i).mem.comp ((measurable_pi_apply i).comp measurable_fst)))).setOf

theorem schedule_pos (ht : 0 ≤ t) {A : Fin n → Sky} (hm : ∀ i, MeasurableSet (A i))
    (hs : ∀ i, A i ⊆ room z t) (ha : ∀ i, 0 < ambient (A i)) :
    0 < fresh univ t {y | schedule A (raw y ∩ room z t)} := by
  let ν := ambient.restrict (room z t)
  have hν : IsFiniteMeasure ν := slab_finite (strip_bounded _ _) _ _
  have hr : MeasurableSet (room z t) := (strip_meas _ _).prod measurableSet_Ioo
  have he : (base.restrict (Saturation.earlier t)ᶜ).restrict (room z t) = ν :=
    slab (subset_univ _) ht _
  have hi : IsFiniteMeasure ((base.restrict (Saturation.earlier t)ᶜ).restrict (room z t)) :=
    he.symm ▸ hν
  have hq := schedule_meas hm
  have hh : fresh univ t {y | schedule A (raw y ∩ room z t)} =
      process ν {x | schedule A (pts x)} := by
    have h := window_law (base.restrict (Saturation.earlier t)ᶜ) hr hq
    simpa only [preimage_ofPred_eq,raw_cut,raw_tag,he] using h
  rw [hh,process_eq,Measure.smul_apply,smul_eq_mul]
  refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (exp_pos _)).ne' ?_
  rw [tables,Measure.sum_apply _ (on_row hq)]
  apply ne_of_gt
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum n)
  rw [Measure.smul_apply,Measure.map_apply (measurable_layer n) (on_row hq),smul_eq_mul]
  refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' (ne_of_gt ?_)
  have hvol : 0 < iidArray ν n (univ.pi A) := by
    rw [iidArray,Measure.pi_pi]
    apply pos_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    unfold ν
    rw [Measure.restrict_apply (hm i),inter_eq_self_of_subset_left (hs i)]
    exact (ha i).ne'
  exact hvol.trans_le (measure_mono fun x hx => ⟨x,rfl,fun i => hx i trivial⟩)

def requested (a b t : ℝ) := strip a b ×ˢ Ioo t (t+1)

theorem requested_sub (t : ℝ) (ha : z-3 ≤ a) (hb : b ≤ z+2) :
    requested a b t ⊆ room z t :=
  prod_mono (prod_mono Subset.rfl (prod_mono (Ioo_subset_Ioo ha hb) Subset.rfl)) Subset.rfl

theorem requested_pos (t : ℝ) (hab : a < b) : 0 < ambient (requested a b t) := by
  rw [requested,ambient,Measure.prod_prod,strip_mass,Real.volume_Ioo]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    (ENNReal.ofReal_pos.mpr (by linarith)).ne'

theorem one_drop (z : ℝ) (ht : 0 ≤ t) (ha : z-1 ≤ a) (hab : a < b) (hb : b ≤ z) :
    0 < fresh univ t {y | ∃ p ∈ requested a b t, raw y ∩ room z t = {p}} := by
  have hp := schedule_pos (z := z) ht (A := fun _ : Fin 1 => requested a b t)
    (fun _ => (strip_meas _ _).prod measurableSet_Ioo)
    (fun _ => requested_sub t (by linarith) (by linarith)) (fun _ => requested_pos t hab)
  apply hp.trans_le
  apply measure_mono
  rintro y ⟨x,hx,h⟩
  exact ⟨x 0,h 0,hx.symm.trans (by ext p; simp [Fin.exists_fin_one,eq_comm])⟩

theorem two_drops (ht : 0 ≤ t) (ha : z-2 ≤ a) (ha' : a < z-1) (hb : z < b) (hb' : b ≤ z+1) :
    0 < fresh univ t {y | ∃ p ∈ requested a (z-1) t, ∃ q ∈ requested z b t,
      raw y ∩ room z t = {p,q}} := by
  let A : Fin 2 → Sky := ![requested a (z-1) t,requested z b t]
  have hm (i) : MeasurableSet (A i) := by
    fin_cases i <;> exact (strip_meas _ _).prod measurableSet_Ioo
  have hs (i) : A i ⊆ room z t := by
    fin_cases i
    · exact requested_sub t (a := a) (b := z-1) (by linarith) (by linarith)
    · exact requested_sub t (a := z) (b := b) (by linarith) (by linarith)
  have hp (i) : 0 < ambient (A i) := by
    fin_cases i
    · exact requested_pos t ha'
    · exact requested_pos t hb
  apply (schedule_pos ht hm hs hp).trans_le
  apply measure_mono
  rintro y ⟨x,hx,h⟩
  exact ⟨x 0,h 0,x 1,h 1,hx.symm.trans (by ext p; simp [Fin.exists_fin_two,eq_comm])⟩

end RsaFormal.ForceFront.Rods
