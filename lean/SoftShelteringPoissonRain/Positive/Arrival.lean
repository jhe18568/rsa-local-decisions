import SoftShelteringPoissonRain.Positive.Recursion
import SoftShelteringPoissonRain.Saturation.Neighborhood

/-! # The first proposal of a prescribed spatial window after a deterministic time -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

variable {D : Set Pose} {u v : ℝ}

def vacant (D : Set Pose) (u v : ℝ) (X : Sky) := ∀ p ∈ X, p ∉ D ×ˢ Ioo u v

def firstIn (D : Set Pose) (u v : ℝ) (p : Atom) (X : Sky) :=
  p ∈ D ×ˢ Ioo u v ∧ vacant D u p.2 X

theorem vacant_meas (hd : MeasurableSet D) (u : ℝ) :
    Measurable (fun z : ℝ × Sample => vacant D u z.1 (raw z.2)) :=
  all_marks measurable_snd (P := fun z p => p ∉ D ×ˢ Ioo u z.1)
    (((hd.mem.comp measurable_snd.fst).and
      ((measurableSet_lt measurable_const measurable_snd.snd).mem.and
        (measurableSet_lt measurable_snd.snd measurable_fst.fst).mem)).not)

theorem firstIn_meas (hd : MeasurableSet D) (u v : ℝ) :
    Measurable (fun z : Atom × Sample => firstIn D u v z.1 (raw z.2)) :=
  ((hd.prod measurableSet_Ioo).mem.comp measurable_fst).and
    ((vacant_meas hd u).comp (measurable_fst.snd.prodMk measurable_snd))

theorem first_unique {X : Sky} (h : Distinct X) {p q} (hp : p ∈ X) (hq : q ∈ X)
    (ha : firstIn D u v p X) (hb : firstIn D u v q X) : p = q :=
  h hp hq (le_antisymm (le_of_not_gt fun e => ha.2 q hq ⟨hb.1.1,hb.1.2.1,e⟩)
    (le_of_not_gt fun e => hb.2 p hp ⟨ha.1.1,ha.1.2.1,e⟩))

theorem first_exists (hb : Bornology.IsBounded D) {ω : Sample} (ha : Aligned ω)
    {p} (hp : p ∈ raw ω) (hs : p ∈ D ×ˢ Ioo u v) :
    ∃ q ∈ raw ω, firstIn D u v q (raw ω) ∧ q.2 ≤ p.2 := by
  have hf := ha.locally_finite (hb.prod
    (isCompact_Icc.isBounded.subset (Ioo_subset_Icc_self (a := u) (b := v))))
  obtain ⟨q,hq,h⟩ := hf.toFinset.exists_min_image Prod.snd ⟨p,hf.mem_toFinset.mpr ⟨hp,hs⟩⟩
  have he := hf.mem_toFinset.mp hq
  refine ⟨q,he.1,⟨he.2,?_⟩,h p (hf.mem_toFinset.mpr ⟨hp,hs⟩)⟩
  rintro r hr ⟨hd,hu,hq⟩
  exact (h r (hf.mem_toFinset.mpr ⟨hr,hd,hu,hq.trans he.2.2.2⟩)).not_gt hq

theorem slab_base (D : Set Pose) (hu : 0 ≤ u) (v : ℝ) :
    base.restrict (D ×ˢ Ioo u v) = ambient.restrict (D ×ˢ Ioo u v) :=
  Measure.restrict_restrict_of_subset fun _ h => ⟨trivial,hu.trans_lt h.2.1⟩

theorem vacant_prob (hd : MeasurableSet D) (hb : Bornology.IsBounded D)
    (hu : 0 ≤ u) (hv : u ≤ v) :
    storm {ω | vacant D u v (raw ω)} =
      ENNReal.ofReal (Real.exp (-(poseMeasure.real D * (v-u)))) := by
  have hf : IsFiniteMeasure (base.restrict (D ×ˢ Ioo u v)) :=
    (slab_base D hu v).symm ▸ slab_finite hb v u
  unfold vacant
  rw [void_law base (hd.prod measurableSet_Ioo),← measureReal_restrict_apply_univ,
    slab_base _ hu,measureReal_restrict_apply_univ,ambient,measureReal_prod_prod,
    Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr hv)]

def future (t : ℝ) : Sky := {p | t < p.2}

theorem ReadsPart.eq {A : Sky} {P : Sky → Prop} {X Y : Sky}
    (h : ReadsPart A P) (he : X ∩ A = Y ∩ A) : P X ↔ P Y :=
  (h X).trans ((iff_of_eq (congrArg P he)).trans (h Y).symm)

theorem ReadsPart.mono {A B : Sky} {P : Sky → Prop}
    (h : ReadsPart A P) (hs : A ⊆ B) : ReadsPart B P :=
  fun _ => h.eq (by rw [inter_assoc,inter_eq_self_of_subset_right hs])

theorem vacant_part (D : Set Pose) (u v : ℝ) :
    ReadsPart (D ×ˢ Ioo u v) (vacant D u v) :=
  fun _ => ⟨fun h p hp => h p hp.1,fun h p hp hs => h p ⟨hp,hs⟩ hs⟩

variable {P : ℝ → Sky → Prop}

theorem first_prob (hd : MeasurableSet D) (hb : Bornology.IsBounded D) (hu : 0 ≤ u)
    (hm : Measurable (fun z : ℝ × Sample => P z.1 (raw z.2)))
    (hr : ∀ s, ReadsPart (future s) (P s)) {q} (hq : q ∈ D ×ˢ Ioo u v) :
    storm {ω | firstIn D u v q (insert q (raw ω)) ∧ P q.2 (insert q (raw ω))} =
      ENNReal.ofReal (Real.exp (-(poseMeasure.real D * (q.2-u)))) *
        storm {ω | P q.2 (raw ω)} := by
  have he (A : Sky) (hn : q ∉ A) (X : Sky) : insert q X ∩ A = X ∩ A := by
    ext p; simp only [mem_inter_iff,mem_insert_iff]; grind
  have hv (X) := (vacant_part D u q.2).eq (he _ (fun h => (lt_irrefl q.2) h.2.2) X)
  have hp (X) := (hr q.2).eq (he _ (lt_irrefl q.2) X)
  simp only [firstIn,hq,true_and,hv,hp]
  rw [← vacant_prob hd hb hu hq.2.1.le]
  exact parts (P := vacant D u q.2) (Q := P q.2) (hd.prod measurableSet_Ioo)
    ((vacant_meas hd u).comp (f := Prod.mk q.2) measurable_prodMk_left)
    (hm.comp (f := Prod.mk q.2) measurable_prodMk_left) (vacant_part _ _ _)
    ((hr q.2).mono fun _ h h' => (lt_asymm h h'.2.2))

end RsaFormal.ForceFront.Positive
