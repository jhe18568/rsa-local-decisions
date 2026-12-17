import SoftShelteringPoissonRain.Saturation.Slab

/-! # Jointly compatible success and killing patterns in a protected window -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

namespace Zone
variable {S : Scene} (Z : Zone S) {Y U : State} {n : ℕ}

variable {Ω : Set Pose} {t : ℝ} {X : Sky}

def together (S : Scene) (X : Sky) := ∀ p ∈ X, ∀ q ∈ X, p ≠ q → ¬ S.collide p.1 q.1

def residual (Y : State) (X : Sky) :=
  {p ∈ Z.V Y | ∀ q ∈ X, ¬ S.collide p q.1}

def block (Y : State) (X : Sky) :=
  (∀ q ∈ X, q.1 ∈ Z.D Y) ∧ together S X ∧ S.window.μ (Z.residual Y X) = 0

def success (Y : State) (X : Sky) :=
  X.Nonempty ∧ (∀ q ∈ X, q.1 ∈ Z.V Y) ∧ together S X

theorem together_meas (S : Scene) : Measurable (fun ω => together S (raw ω)) := by
  have he : Measurable (fun z : (Sample × Atom) × Atom =>
      z.1.2 ≠ z.2 → ¬ S.collide z.1.2.1 z.2.1) :=
    (measurableSet_eq_fun measurable_fst.snd measurable_snd).compl.mem.imp
      (hit_comp S (u := fun z : (Sample × Atom) × Atom => z.1.2.1)
        (v := fun z => z.2.1) measurable_fst.snd.fst measurable_snd.fst).compl.mem
  exact all_marks measurable_id
    (P := fun ω p => ∀ q ∈ raw ω, p ≠ q → ¬ S.collide p.1 q.1)
    (all_marks measurable_fst (P := fun z q => z.2 ≠ q → ¬ S.collide z.2.1 q.1) he)

theorem residual_meas (Y : State) :
    MeasurableSet {z : Sample × Pose | z.2 ∈ Z.residual Y (raw z.1)} := by
  have hm : Measurable (fun z : Sample × Pose => ∀ q ∈ raw z.1, ¬ S.collide z.2 q.1) :=
    all_marks measurable_fst (P := fun z q => ¬ S.collide z.2 q.1)
      (hit_comp S (u := fun z : (Sample × Pose) × Atom => z.1.2)
        (v := fun z => z.2.1) measurable_fst.snd measurable_snd.fst).compl.mem
  exact ((Z.V_meas Y).preimage measurable_snd).inter hm.setOf

theorem block_meas (Y : State) : MeasurableSet {ω | Z.block Y (raw ω)} := by
  have hm : Measurable (fun ω => S.window.μ (Z.residual Y (raw ω))) :=
    measurable_measure_prodMk_left (Z.residual_meas Y)
  exact (all_marks measurable_id (P := fun _ q => q.1 ∈ Z.D Y)
    ((Z.D_meas Y).mem.comp measurable_snd.fst)).setOf.inter
    ((together_meas S).setOf.inter (measurableSet_eq_fun hm measurable_const))

theorem success_meas (Y : State) : MeasurableSet {ω | Z.success Y (raw ω)} := by
  have he (ω) : (raw ω).Nonempty ↔ ∃ q ∈ raw ω, True := by simp [Set.Nonempty]
  simp only [success,he]
  exact (search measurable_id (P := fun _ _ => True) measurable_const).setOf.inter
    ((all_marks measurable_id (P := fun _ q => q.1 ∈ Z.V Y)
      ((Z.V_meas Y).mem.comp measurable_snd.fst)).setOf.inter (together_meas S).setOf)

theorem residual_row (Y : State) (x : Row Pose n) : Z.residual Y (range x) =
    Z.V (Y ∪ cfg ⟨n,fun i => (x i).1⟩) := by
  ext p
  simp [residual,V_join,cfg_mem]

theorem block_of_witness {x : Row Pose n}
    (hw : (fun i => (x i).1) ∈ Z.witness Y n) : Z.block Y (range x) := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact hw.1 i
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hn
    exact hw.2.1 i j (fun he => hn (congrArg _ he))
  · rw [Z.residual_row]; exact hw.2.2

theorem witness_of_block {x : Row Pose n} (hx : Function.Injective x)
    (hb : Z.block Y (range x)) : (fun i => (x i).1) ∈ Z.witness Y n := by
  refine ⟨fun i => hb.1 _ ⟨i,rfl⟩,fun i j h => hb.2.1 _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    (hx.ne h),?_⟩
  rw [v,← Z.residual_row]
  exact hb.2.2

theorem force_block (he : Z.Encloses Ω) (ht : 0 ≤ t) (ha : Z.threat Y) :
    0 < fresh Ω t {y | Z.block Y (raw y ∩ Z.slabSet t 1)} := by
  obtain ⟨n,_,h⟩ := ha
  exact Z.force_slab he ht (Z.witness_meas Y n) (fun _ h i => Z.H_in (h.1 i).1)
    h (Z.block_meas Y) (fun _ => Z.block_of_witness)

theorem force_hit (he : Z.Encloses Ω) (ht : 0 ≤ t) (hv : 0 < Z.v Y) :
    0 < fresh Ω t {y | Z.success Y (raw y ∩ Z.slabSet t 1)} := by
  let A := univ.pi (fun _ : Fin 1 => Z.V Y)
  have hm : MeasurableSet A := MeasurableSet.univ_pi fun _ => Z.V_meas _
  have hp : 0 < iidArray S.window.μ 1 A := by
    simpa [A,iidArray,Measure.pi_pi,v] using hv
  refine Z.force_slab he ht hm (fun x hx i => Z.C_in (hx i trivial).1) hp
    (Z.success_meas _) ?_
  intro x hx
  refine ⟨⟨_,0,rfl⟩,?_,?_⟩
  · rintro _ ⟨i,rfl⟩; exact hx _ trivial
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hn
    exact (hn (congrArg x (Subsingleton.elim i j))).elim

end Zone
end RsaFormal.ForceFront.Saturation
