import SoftShelteringPoissonRain.Fluctuation.LocalTest.TreeBound

/-! # An exact existential test on the centre and its neighbouring rain -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Test

variable {S : Scene} {B D : Set Pose} {X Y : Sky} {u v : ℝ}

theorem residual_meas (S : Scene) (hd : MeasurableSet D) (hc : Y.Countable) :
    MeasurableSet (Positive.residual S D Y) := by
  have he : Positive.residual S D Y = D \ ⋃ q : Y, ban S q.val.1 := by
    ext x; simp [Positive.residual,ban]
  have : Countable Y := hc
  rw [he]; exact hd.diff (MeasurableSet.iUnion fun _ => ban_meas S _)

theorem residual_joint {E : Type} [MeasurableSpace E] {n : ℕ} {x : E → RowT n}
    (S : Scene) (hd : MeasurableSet D) (hx : Measurable x) :
    Borel (fun e => Positive.residual S D (range (x e))) := by
  simp only [Borel,Positive.residual,mem_ofPred_eq,forall_mem_range]
  exact (hd.mem.comp measurable_snd).and (Measurable.forall fun i =>
    (hit_comp S measurable_snd (((measurable_pi_apply i).comp hx).comp measurable_fst).fst).mem.not)

theorem selections {E : Type} [MeasurableSpace E] {f : E → Sample} (hf : Measurable f)
    {A : E → Sky → Prop}
    (hm : ∀ n : ℕ, Measurable fun z : E × RowT n => A z.1 (range z.2)) :
    Measurable fun e => contains (A e) (raw (f e)) := by
  have he (e) : contains (A e) (raw (f e)) ↔
      ∃ n, ∃ y : RowT n, range y ⊆ raw (f e) ∧ A e (range y) := by
    constructor
    · rintro ⟨Y,hy,hf,h⟩
      let b := hf.toFinset.equivFin.symm
      let y := fun j => (b j).val
      have h' : range y = Y := by
        ext q
        exact ⟨by rintro ⟨j,rfl⟩; exact hf.mem_toFinset.mp (b j).property,
          fun hq => ⟨b.symm ⟨q,hf.mem_toFinset.mpr hq⟩,congrArg Subtype.val (b.apply_symm_apply _)⟩⟩
      exact ⟨_,y,by rw [h']; exact ⟨hy,h⟩⟩
    · rintro ⟨_,y,hy,h⟩; exact ⟨_,hy,finite_range y,h⟩
  simp only [he]
  exact Measurable.exists fun n => select_n n hf (A := fun e y => A e (range y)) (hm n)

def plan (S : Scene) (B D : Set Pose) (u v : ℝ) (X Y : Sky) :=
  Y ⊆ B ×ˢ Ioo u v ∧
  (∀ p ∈ Y, ∀ q ∈ Y, p ≠ q → ¬S.collide p.1 q.1) ∧
  (∀ p ∈ X, p ∈ D ×ˢ Ioo u v → stops S Y p) ∧
  0 < poseMeasure (Positive.residual S D Y)

/-- The rain in D is mandatory. A selected centre mark stops itself,
any omitted centre mark must be stopped by an earlier selection on a tie-free rain. -/
def bad (S : Scene) (B D : Set Pose) (t : ℝ) (X : Sky) :=
  contains (plan S B D 0 t X) X

def chance (S : Scene) (B D : Set Pose) (t : ℝ) :=
  storm {ω | bad S B D t (raw ω)}

theorem bad_meas (S : Scene) (hb : MeasurableSet B) (hd : MeasurableSet D) (t) :
    Measurable fun ω => bad S B D t (raw ω) := by
  refine selections measurable_id (A := fun ω => plan S B D 0 t (raw ω)) ?_
  intro n
  have hm (i) : Measurable (fun z : Sample × RowT n => z.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hp := residual_joint (E := Sample × RowT n) S hd measurable_snd
  simp only [plan,range_subset_iff,forall_mem_range]
  exact (Measurable.forall fun i => ((hb.prod measurableSet_Ioo).mem.comp (hm i))).and
    ((Measurable.forall fun i => Measurable.forall fun j =>
      (measurableSet_eq_fun (hm i) (hm j)).mem.not.imp (hit_comp S (hm i).fst (hm j).fst).mem.not).and
      ((all_marks measurable_fst (P := fun (z : Sample × RowT n) p =>
        p ∈ D ×ˢ Ioo 0 t → stops S (range z.2) p)
        (((hd.prod measurableSet_Ioo).mem.comp measurable_snd).imp
          (Task.row_stops S measurable_fst.snd measurable_snd))).and
        (measurableSet_lt measurable_const (measurable_measure_prodMk_left (ν := poseMeasure)
          (show Measurable _ from hp).setOf)).mem))

theorem bad_reads (S : Scene) (hs : D ⊆ B) (t) :
    ReadsPart (B ×ˢ Ioo 0 t) (bad S B D t) := by
  intro X
  constructor
  · rintro ⟨Y,hy,hf,hb,hc,he,hv⟩
    exact ⟨Y,subset_inter hy hb,hf,hb,hc,fun p hp => he p hp.1,hv⟩
  · rintro ⟨Y,hy,hf,hb,hc,he,hv⟩
    exact ⟨Y,hy.trans inter_subset_left,hf,hb,hc,fun p hp h => he p ⟨hp,hs h.1,h.2⟩ h,hv⟩

end Test

end RsaFormal.ForceFront.Fluctuation
