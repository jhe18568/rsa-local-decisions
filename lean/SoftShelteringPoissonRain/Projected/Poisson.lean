import SoftShelteringPoissonRain.Projected.Counts

/-! # Joint count laws after forgetting auxiliary marks of mass one -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Projected
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive Real


variable {ι : Type} {D : ι → Sky} {α : Type} [MeasurableSpace α]
  {f : Atom → α} {A : Sky} {ν : Measure α}

theorem joint_counts (hm : ∀ i, MeasurableSet (D i)) (hf : ∀ i, base (D i) ≠ ⊤)
    (hd : Pairwise (fun i j => Disjoint (D i) (D j))) (I : Finset ι) (k : ι → ℕ) :
    storm {ω | ∀ i ∈ I, (raw ω ∩ D i).encard = k i} =
      ∏ i ∈ I, poissonWeight (base (D i)).toNNReal (k i) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    let P := fun X : Sky => (X ∩ D a).encard = k a
    let Q := fun X : Sky => ∀ i ∈ I, (X ∩ D i).encard = k i
    have hp : ReadsPart (D a) P := by
      intro X
      simp [P,inter_assoc]
    have hq : ReadsPart (D a)ᶜ Q := by
      intro X
      refine forall_congr' fun i => forall_congr' fun hi => ?_
      have hs : D i ⊆ (D a)ᶜ := disjoint_left.mp (hd (show i ≠ a by rintro rfl; contradiction))
      rw [inter_assoc,inter_eq_self_of_subset_right hs]
    have hm' : Measurable (fun ω => Q (raw ω)) := by
      have heq (ω : Sample) : Q (raw ω) ↔ ∀ i : ↥I, (raw ω ∩ D i).encard = k i :=
        ⟨fun hh i => hh _ i.property,fun hh i hi => hh ⟨i,hi⟩⟩
      simp only [heq]
      exact Measurable.forall fun i => window_count_meas (hm i) (k i)
    simp only [Finset.forall_mem_insert,Finset.prod_insert ha]
    rw [parts (P := P) (Q := Q) (hm a) (window_count_meas (hm a) (k a)) hm' hp hq]
    unfold P Q
    rw [ih,window_count (hm a) (hf a)]

theorem project_count (hA : MeasurableSet A) (hp : MeasurePreserving f (base.restrict A) ν)
    (hi : ∀ X, Distinct X → InjOn f X) (B : ι → Set α) (hm : ∀ i, MeasurableSet (B i))
    (hf : ∀ i, ν (B i) ≠ ⊤) (hd : Pairwise (fun i j => Disjoint (B i) (B j)))
    (I : Finset ι) (k : ι → ℕ) :
    storm {ω | ∀ i ∈ I, (f '' (raw ω ∩ A) ∩ B i).encard = k i} =
      ∏ i ∈ I, poissonWeight (ν (B i)).toNNReal (k i) := by
  let D := fun i => A ∩ f ⁻¹' B i
  have h (i) : MeasurableSet (D i) := hA.inter ((hm i).preimage hp.measurable)
  have he (i) : base (D i) = ν (B i) := by
    rw [← hp.measure_preimage (hm i).nullMeasurableSet,Measure.restrict_apply
      ((hm i).preimage hp.measurable),inter_comm]
  have hd' : Pairwise (fun i j => Disjoint (D i) (D j)) := fun _ _ hij =>
    disjoint_left.mpr fun _ h₁ h₂ => disjoint_left.mp (hd hij) h₁.2 h₂.2
  refine Eq.trans ?_ ((joint_counts h (fun i => (he i).trans_ne (hf i)) hd' I k).trans ?_)
  · apply measure_congr
    filter_upwards [distinct univ] with ω hh
    apply propext
    refine forall_congr' fun i => forall_congr' fun _ => ?_
    rw [← image_inter_preimage,(hi _ hh).mono (inter_subset_left.trans
      inter_subset_left) |>.encard_image,inter_assoc]
  · simp only [he]

theorem project_finite (hp : MeasurePreserving f (base.restrict A) ν)
    (hA : MeasurableSet A) {B : Set α} (hm : MeasurableSet B) (hf : ν B ≠ ⊤) :
    ∀ᵐ ω ∂storm, (f '' (raw ω ∩ A) ∩ B).Finite := by
  have he : base (A ∩ f ⁻¹' B) = ν B := by
    rw [← hp.measure_preimage hm.nullMeasurableSet,
      Measure.restrict_apply (hm.preimage hp.measurable),inter_comm]
  filter_upwards [finite_window (hA.inter (hm.preimage hp.measurable)) (he.trans_ne hf)]
    with ω hw
  rw [← image_inter_preimage,inter_assoc]
  exact hw.image f

/-- Tests on arbitrary Borel sets of finite intensity. The index set
need not be countable, since only finite joint laws are specified. -/
structure PoissonCounts (P : Measure Sample) (ν : Measure α) (r : Sample → Set α) : Prop where
  events : ∀ B, MeasurableSet B → ∀ n : ℕ, MeasurableSet {ω | (r ω ∩ B).encard = n}
  finite : ∀ B, MeasurableSet B → ν B ≠ ⊤ → ∀ᵐ ω ∂P, (r ω ∩ B).Finite
  counts : ∀ {ι : Type} (B : ι → Set α), (∀ i, MeasurableSet (B i)) →
    (∀ i, ν (B i) ≠ ⊤) → Pairwise (fun i j => Disjoint (B i) (B j)) →
    ∀ (I : Finset ι) (k : ι → ℕ),
      P {ω | ∀ i ∈ I, (r ω ∩ B i).encard = k i} =
        ∏ i ∈ I, poissonWeight (ν (B i)).toNNReal (k i)

theorem poisson_projection [MeasurableEq α] (hA : MeasurableSet A)
    (hp : MeasurePreserving f (base.restrict A) ν) (hi : ∀ X, Distinct X → InjOn f X) :
    PoissonCounts storm ν (fun ω => f '' (raw ω ∩ A)) := by
  refine ⟨?_,fun _ hb hf => project_finite hp hA hb hf,
    fun B hm hf hd I k => project_count hA hp hi B hm hf hd I k⟩
  intro B hb n
  have h := (image_count_meas hp.measurable n).comp
    (cut_meas (hA.inter (hb.preimage hp.measurable)))
  simpa only [Function.comp_def,raw_cut,← inter_assoc,image_inter_preimage] using h.setOf

end RsaFormal.ForceFront.Projected
