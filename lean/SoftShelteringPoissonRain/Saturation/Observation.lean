import SoftShelteringPoissonRain.Saturation.State

/-! # Reading a bounded part of an infinite accepted history measurably -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

open Filter

def accum (ω : Sample) : ℕ → Rain
  | 0 => ⟨0,Fin.elim0⟩
  | k+1 => append (accum ω k) (ω k)

theorem accum_meas (n : ℕ) : Measurable (fun ω => accum ω n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact append_meas.comp (f := fun ω => (accum ω n,ω n))
      (ih.prodMk (measurable_pi_apply _))

theorem accum_iff (ω : Sample) (n : ℕ) (q : Atom) :
    q ∈ pts (accum ω n) ↔ ∃ i < n, q ∈ pts (ω i) := by
  induction n with
  | zero => simp [accum,pts]
  | succ n ih =>
    rw [accum,pts_append,mem_union,ih]
    constructor
    · rintro (⟨i,h,hq⟩|h)
      · exact ⟨i,by omega,hq⟩
      · exact ⟨n,by omega,h⟩
    · rintro ⟨i,h,hq⟩
      rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl|hi
      · exact .inr hq
      · exact .inl ⟨i,hi,hq⟩

def observed (S : Scene) (k : ℕ) (ω : Sample) :=
  poses (keep {p | chosen S (raw ω) p ∧ p.1 ∈ S.F} (accum ω k))

theorem observed_meas (S : Scene) (k : ℕ) : Measurable (observed S k) := by
  have hm := keep_joint (D := fun ω => {p | chosen S (raw ω) p ∧ p.1 ∈ S.F})
    ((chosen_meas S).setOf.inter (S.borel.preimage measurable_snd.fst))
  exact poses_meas.comp (hm.comp (measurable_id.prodMk (accum_meas k)))

theorem observed_mem (S : Scene) (ω : Sample) (k : ℕ) (x : Pose) :
    x ∈ cfg (observed S k ω) ↔
    ∃ t, (x,t) ∈ pts (accum ω k) ∧ chosen S (raw ω) (x,t) ∧ x ∈ S.F := by
  let A : Sky := {p | chosen S (raw ω) p ∧ p.1 ∈ S.F}
  let a := keep A (accum ω k)
  have he : x ∈ cfg (observed S k ω) ↔ ∃ t, (x,t) ∈ pts a := by
    rw [observed,cfg_mem]
    change (∃ i, (a.2 i).1 = x) ↔ _
    exact ⟨by rintro ⟨i,rfl⟩; exact ⟨_,i,rfl⟩,
      by rintro ⟨t,i,hi⟩; exact ⟨i,congrArg Prod.fst hi⟩⟩
  rw [he]
  unfold a
  simp only [pts_keep,A,mem_inter_iff,mem_ofPred_eq]

theorem held_eventual (S : Scene) (ω : Sample) (x : Pose) :
    x ∈ held S (raw ω) ↔ ∀ᶠ k in atTop, x ∈ cfg (observed S k ω) := by
  constructor
  · rintro ⟨hx,t,hq,hc⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hq
    exact (eventually_gt_atTop i).mono fun k hk =>
      (observed_mem S ω k x).mpr ⟨t,(accum_iff _ _ _).mpr ⟨i,hk,hi⟩,hc,hx⟩
  · intro h
    obtain ⟨k,hk⟩ := h.exists
    obtain ⟨t,ht,hc,hx⟩ := (observed_mem S ω k x).mp hk
    obtain ⟨i,_,hi⟩ := (accum_iff _ _ _).mp ht
    exact ⟨hx,t,mem_iUnion.mpr ⟨i,hi⟩,hc⟩

def completeAt (S : Scene) (k : ℕ) (ω : Sample) :=
  ∀ q ∈ raw ω, chosen S (raw ω) q → q.1 ∈ S.F → q.1 ∈ cfg (observed S k ω)

theorem cfg_mem_meas : MeasurableSet {z : Pose × CloudP | z.1 ∈ cfg z.2} := by
  apply measurable_cloud_sections
  intro n
  change MeasurableSet {z : Pose × (Fin n → Pose) | z.1 ∈ cfg ⟨n,z.2⟩}
  simp only [cfg_mem]
  exact (Measurable.exists fun i => (measurableSet_eq_fun
    ((measurable_pi_apply i).comp measurable_snd) measurable_fst).mem).setOf

theorem completeAt_meas (S : Scene) (k : ℕ) : Measurable (completeAt S k) :=
  all_marks measurable_id (P := fun ω q =>
    chosen S (raw ω) q → q.1 ∈ S.F → q.1 ∈ cfg (observed S k ω))
      ((chosen_meas S).imp ((S.borel.mem.comp measurable_snd.fst).imp
        (cfg_mem_meas.mem.comp (measurable_snd.fst.prodMk
          ((observed_meas S k).comp measurable_fst)))))

theorem complete_iff (S : Scene) (ω : Sample) (k : ℕ) :
    completeAt S k ω ↔ held S (raw ω) = ↑(cfg (observed S k ω)) := by
  constructor
  · intro h
    ext x
    constructor
    · rintro ⟨hp,t,ht,hc⟩
      exact h _ ht hc hp
    · intro hx
      obtain ⟨t,ht,hc,hp⟩ := (observed_mem S ω k x).mp hx
      obtain ⟨i,_,hi⟩ := (accum_iff _ _ _).mp ht
      exact ⟨hp,t,mem_iUnion.mpr ⟨i,hi⟩,hc⟩
  · intro h q hq hc hp
    exact (show q.1 ∈ (↑(cfg (observed S k ω)) : Set Pose) from h ▸
      (show q.1 ∈ held S (raw ω) from ⟨hp,q.2,hq,hc⟩))

theorem held_finite_iff (S : Scene) (ω : Sample) :
    (held S (raw ω)).Finite ↔ ∃ k, completeAt S k ω := by
  constructor
  · intro h
    have he : ∀ᶠ k in atTop, ∀ x ∈ held S (raw ω), x ∈ cfg (observed S k ω) :=
      h.eventually_all.mpr fun x hx => (held_eventual S ω x).mp hx
    obtain ⟨k,hk⟩ := he.exists
    exact ⟨k,fun q hq hc hp => hk q.1 ⟨hp,q.2,hq,hc⟩⟩
  · rintro ⟨k,hk⟩
    rw [(complete_iff _ _ _).mp hk]
    exact Finset.finite_toSet _

theorem seen_meas (S : Scene) {B : Set State} (hb : MeasurableSet (cfg ⁻¹' B)) :
    MeasurableSet {ω | seen S (raw ω) ∈ B} := by
  have he (ω : Sample) : seen S (raw ω) ∈ B ↔
      (∃ k, completeAt S k ω ∧ cfg (observed S k ω) ∈ B) ∨
        (¬ ∃ k, completeAt S k ω) ∧ (∅ : State) ∈ B := by
    have hw (k) (h : completeAt S k ω) : seen S (raw ω) = cfg (observed S k ω) := by
      ext x
      rw [seen_mem_finite ((held_finite_iff _ _).mpr ⟨k,h⟩),(complete_iff _ _ _).mp h]
      rfl
    by_cases h : ∃ k, completeAt S k ω
    · obtain ⟨k,hk⟩ := h
      exact ⟨fun hb => .inl ⟨k,hk,hw k hk ▸ hb⟩,
        by rintro (⟨j,hj,hb'⟩|h'); exact (hw j hj).symm ▸ hb'; exact (h'.1 ⟨k,hk⟩).elim⟩
    · have h' := mt (held_finite_iff _ _).mp h
      simp [seen,h',not_exists.mp h]
  simp only [he]
  exact ((Measurable.exists fun k => (completeAt_meas S k).and
    (hb.mem.comp (observed_meas S k))).or
    ((Measurable.exists (completeAt_meas S)).not.and measurable_const)).setOf

end RsaFormal.ForceFront.Saturation
