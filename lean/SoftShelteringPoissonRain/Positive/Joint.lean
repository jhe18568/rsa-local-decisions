import SoftShelteringPoissonRain.Positive.Live

/-! # Lifting a joint spatial volume to a chronological row -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

abbrev times := volume.restrict (Ioi (0:ℝ))
abbrev vector (n : ℕ) := Fin n → Pose

def residue (S : Scene) (C : Set Pose) {n : ℕ} (x : vector n) :=
  {p ∈ C | ∀ i, ¬ S.collide p (x i)}

def killers (S : Scene) (C D : Set Pose) (n : ℕ) :=
  {x : vector n | (∀ i, x i ∈ D) ∧ Zone.compatiblePoses S x ∧ poseMeasure (residue S C x) = 0}

def threat (S : Scene) (C D : Set Pose) :=
  ∃ n > 0, 0 < iidArray poseMeasure n (killers S C D n)

variable {S : Scene} {C D : Set Pose} {n : ℕ}

theorem killers_joint {E : Type*} [MeasurableSpace E] {A B : E → Set Pose}
    (S : Scene) (ha : Measurable (fun z : E × Pose => z.2 ∈ A z.1))
    (hb : Measurable (fun z : E × Pose => z.2 ∈ B z.1)) (n) :
    MeasurableSet {z : E × vector n | z.2 ∈ killers S (A z.1) (B z.1) n} := by
  have hi (i : Fin n) : Measurable (fun z : E × vector n => z.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hc : Measurable (fun z : E × vector n => Zone.compatiblePoses S z.2) :=
    Measurable.forall fun i => Measurable.forall fun j =>
      measurable_const.imp (hit_comp S (hi i) (hi j)).compl.mem
  have hr : MeasurableSet {z : (E × vector n) × Pose |
      z.2 ∈ residue S (A z.1.1) z.1.2} :=
    ((ha.comp (measurable_fst.fst.prodMk measurable_snd)).and
      (Measurable.forall fun i =>
        (hit_comp S measurable_snd ((hi i).comp measurable_fst)).compl.mem)).setOf
  have hm : Measurable (fun z : E × vector n => poseMeasure (residue S (A z.1) z.2)) :=
    measurable_measure_prodMk_left hr
  exact ((Measurable.forall fun i => hb.comp (measurable_fst.prodMk (hi i))).and
    (hc.and (measurableSet_eq_fun hm measurable_const).mem)).setOf

theorem killers_meas (S : Scene) (hc : MeasurableSet C) (hd : MeasurableSet D) (n) :
    MeasurableSet (killers S C D n) :=
  (killers_joint (A := fun _ : Unit => C) (B := fun _ => D) S (hc.mem.comp measurable_snd)
    (hd.mem.comp measurable_snd) n).preimage (measurable_prodMk_left (x := ()))

def sites (x : RowT n) : vector n := fun i => (x i).1

theorem residual_sites (S : Scene) (C) (x : RowT n) :
    residual S C (range x) = residue S C (sites x) := by
  ext p
  simp [residual,residue,sites]

theorem split_base : base = poseMeasure.prod times := by
  have h := Measure.prod_restrict (μ := poseMeasure) (ν := volume) (univ : Set Pose) (Ioi (0:ℝ))
  rw [Measure.restrict_univ] at h
  exact h.symm

theorem split_row (n) :
    MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow Pose ℝ (Fin n))
      (iidArray base n) ((iidArray poseMeasure n).prod (iidArray times n)) := by
  rw [split_base]
  exact measurePreserving_arrowProdEquivProdArrow _ _ _ _ _

theorem joint_zero {A : Set (vector n)} (ha : MeasurableSet A)
    (hz : iidArray poseMeasure n A = 0) : ∀ᵐ x ∂iidArray base n, sites x ∉ A := by
  have h := (split_row n).measure_preimage (ha.prod MeasurableSet.univ).nullMeasurableSet
  rw [Measure.prod_prod,hz,zero_mul] at h
  exact (measure_eq_zero_iff_ae_notMem.mp h).mono fun _ hx hm => hx ⟨hm,trivial⟩

theorem joint_positive {A : Set (vector n)} (ha : MeasurableSet A)
    (hp : 0 < iidArray poseMeasure n A) :
    0 < iidArray base n {x | sites x ∈ A ∧ StrictMono (Prod.snd ∘ x)} := by
  let B := fun i : Fin n => Ioo (i.val:ℝ) (i.val+1:ℝ)
  have hb : MeasurableSet (univ.pi B) := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hh (i) : times (B i) = 1 := by
    have hs : B i ⊆ Ioi (0:ℝ) := fun _ h => lt_of_le_of_lt (Nat.cast_nonneg _) h.1
    rw [times,Measure.restrict_apply' measurableSet_Ioi,inter_eq_self_of_subset_left hs,
      Real.volume_Ioo,add_sub_cancel_left,ENNReal.ofReal_one]
  have h := (split_row n).measure_preimage (ha.prod hb).nullMeasurableSet
  rw [Measure.prod_prod,iidArray,Measure.pi_pi] at h
  simp only [hh,Finset.prod_const_one,mul_one] at h
  refine (hp.trans_eq h.symm).trans_le (measure_mono ?_)
  intro x hx
  have ht (i) : (x i).2 ∈ B i := hx.2 i trivial
  exact ⟨hx.1,fun i j hij => (ht i).2.trans
    (lt_of_le_of_lt (by exact_mod_cast (show i.val + 1 ≤ j.val from hij)) (ht j).1)⟩

end RsaFormal.ForceFront.Positive
