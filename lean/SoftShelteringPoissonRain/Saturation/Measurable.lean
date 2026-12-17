import SoftShelteringPoissonRain.Saturation.History

/-! # Measurability of the infinite input and the causal decisions -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

/-- Quantification over input proposals, jointly in any parameter. -/
theorem search {E : Type*} [MeasurableSpace E] {f : E → Sample}
    (hf : Measurable f) {P : E → Atom → Prop}
    (hP : Measurable (fun z : E × Atom => P z.1 z.2)) :
    Measurable (fun x => ∃ p ∈ raw (f x), P x p) := by
  let q (i j : ℕ) (ω : Sample) : Atom :=
    if h : j < (ω i).1 then (ω i).2 ⟨j,h⟩ else 0
  have he (x) : (∃ p ∈ raw (f x), P x p) ↔
      ∃ i j : ℕ, j < (f x i).1 ∧ P x (q i j (f x)) := by
    constructor
    · rintro ⟨p,hp,h⟩
      obtain ⟨i,j,rfl⟩ := mem_iUnion.mp hp
      exact ⟨i,j.val,j.isLt,by simpa [q,j.isLt]⟩
    · rintro ⟨i,j,hj,h⟩
      exact ⟨_,mem_iUnion.mpr ⟨i,⟨j,hj⟩,rfl⟩,by simpa [q,hj] using h⟩
  simp_rw [he]
  have hi (i) : Measurable (fun x => f x i) := (measurable_pi_apply i).comp hf
  exact Measurable.exists fun i => Measurable.exists fun j =>
    (measurableSet_lt measurable_const (measurable_cloud_count.comp (hi i))).mem.and
      (hP.comp (measurable_id.prodMk ((measurable_cloud_getD j 0).comp (hi i))))

theorem all_marks {E : Type*} [MeasurableSpace E] {f : E → Sample}
    (hf : Measurable f) {P : E → Atom → Prop}
    (hP : Measurable (fun z : E × Atom => P z.1 z.2)) :
    Measurable (fun x => ∀ p ∈ raw (f x), P x p) := by
  simpa only [not_exists,not_and,not_not] using (search hf (P := fun x p => ¬ P x p) hP.not).not

theorem pred_meas (S : Scene) : Measurable (fun z : (Sample × Atom) × Atom => pred S z.1.2 z.2) :=
  (measurableSet_lt measurable_snd.snd measurable_fst.snd.snd).mem.and
    (hit_comp S measurable_fst.snd.fst measurable_snd.fst).mem

theorem chain_meas (S : Scene) (n : ℕ) :
    Measurable (fun z : Sample × Atom => chain S (raw z.1) n z.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact search measurable_fst (P := fun z q => pred S z.2 q ∧ chain S (raw z.1) n q)
      ((pred_meas S).and (ih.comp (measurable_fst.fst.prodMk measurable_snd)))

theorem decide_meas (S : Scene) (n : ℕ) :
    Measurable (fun z : Sample × Atom => decideAt S (raw z.1) n z.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (search measurable_fst (P := fun z q => pred S z.2 q ∧ decideAt S (raw z.1) n q)
      ((pred_meas S).and (ih.comp (measurable_fst.fst.prodMk measurable_snd)))).not

theorem chosen_meas (S : Scene) :
    Measurable (fun z : Sample × Atom => chosen S (raw z.1) z.2) :=
  Measurable.exists fun n => (chain_meas S n).not.and (decide_meas S n)

theorem causal_meas (S : Scene) : MeasurableSet {ω | Causal S (raw ω)} :=
  (all_marks measurable_id (P := fun ω p => ∃ n, ¬ chain S (raw ω) n p)
    (Measurable.exists fun n => (chain_meas S n).not)).setOf

def Distinct (X : Sky) := Set.InjOn Prod.snd X

theorem distinct_meas : MeasurableSet {ω | Distinct (raw ω)} :=
  (all_marks measurable_id (P := fun ω p => ∀ q ∈ raw ω, p.2 = q.2 → p = q)
    (all_marks measurable_fst (P := fun z q => z.2.2 = q.2 → z.2 = q)
      (Measurable.imp (measurableSet_eq_fun measurable_fst.snd.snd measurable_snd.snd).mem
        (measurableSet_eq_fun measurable_fst.snd measurable_snd).mem))).setOf

theorem support_meas {D : Sky} (hd : MeasurableSet D) :
    MeasurableSet {ω | raw ω ⊆ D} :=
  (all_marks measurable_id (P := fun _ q => q ∈ D) (hd.mem.comp measurable_snd)).setOf

def struck (S : Scene) (C : Set Pose) (X : Sky) := ∃ p ∈ winnersAt S X, p.1 ∈ C

theorem struck_meas (S : Scene) {C : Set Pose} (hc : MeasurableSet C) :
    MeasurableSet {ω | struck S C (raw ω)} := by
  have he (ω) : struck S C (raw ω) ↔
      ∃ p ∈ raw ω, chosen S (raw ω) p ∧ p.1 ∈ C := by simp [struck,winnersAt,and_assoc]
  simp only [he]
  exact (search measurable_id ((chosen_meas S).and (hc.mem.comp measurable_snd.fst))).setOf

end RsaFormal.ForceFront.Saturation
