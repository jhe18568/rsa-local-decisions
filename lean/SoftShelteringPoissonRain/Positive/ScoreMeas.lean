import SoftShelteringPoissonRain.Positive.Scores

/-! # Residual scores are measurable configuration tests in the midpoint law -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

def observe (f : Set Pose → ℝ) : Test := fun Y => f (Y : Set Pose)

theorem allowed_joint (S : Scene) :
    Measurable (fun z : CloudP × Pose => z.2 ∈ allowed S (cfg z.1)) := by
  rw [← measurableSet_setOfPred]
  have he : MeasurableSet {z : Pose × CloudP | z.1 ∈ allowed S (cfg z.2)} := by
    apply measurable_cloud_sections
    intro n
    change MeasurableSet {z : Pose × vector n | z.1 ∈ allowed S (cfg ⟨n,z.2⟩)}
    have hh (z : Pose × vector n) :
        z.1 ∈ allowed S (cfg ⟨n,z.2⟩) ↔ ∀ i, ¬ S.collide z.1 (z.2 i) := by
      simp [allowed_mem,cfg_mem]
    simp only [hh]
    exact (Measurable.forall fun i => (hit_comp S measurable_fst
      ((measurable_pi_apply i).comp measurable_snd)).compl.mem).setOf
  simpa only [preimage_ofPred_eq,Prod.fst_swap,Prod.snd_swap] using
    he.preimage (measurable_swap (α := CloudP) (β := Pose))

theorem left_joint (S : Scene) {C : Set Pose} (hc : MeasurableSet C) :
    Measurable (fun z : CloudP × Pose => z.2 ∈ leftOver S C (cfg z.1)) :=
  (hc.mem.comp measurable_snd).and (allowed_joint S)

theorem residual_meas (S : Scene) {Q : Task} (hb : Q.Borel) (n : ℕ) :
    Reads (observe fun Y => ((Q.thin (allowed S Y)).mass S n).toReal) := by
  have ha : Measurable (fun z : CloudP × Atom => z.2 ∈ space (allowed S (cfg z.1))) :=
    (allowed_joint S).comp (f := fun z : CloudP × Atom => (z.1,z.2.1))
      (measurable_fst.prodMk measurable_snd.fst)
  have h : Task.Family (fun a : CloudP => Q.thin (allowed S (cfg a))) :=
    ⟨left_joint S hb.domain,left_joint S hb.localSet,(hb.test.mem.comp measurable_snd).and ha,
      measurable_const,(hb.marked.mem.comp measurable_snd).and ha,
      fun i => (hb.windows i).mem.comp measurable_snd⟩
  exact (h.mass S n).ennreal_toReal

namespace Panel
variable (P : Panel) (n : ℕ)

theorem reads_i : Measurable (fun a => P.I (cfg a)) := by
  rw [← measurableSet_setOfPred]
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  change MeasurableSet {x : vector n | P.I (cfg ⟨n,x⟩)}
  have h (x : vector n) : P.I (cfg ⟨n,x⟩) ↔ ∃ i, x i ∈ P.C := by simp [I,reached,cfg_mem]
  simp only [h]
  exact (Measurable.exists fun i => P.ok.target.mem.comp (measurable_pi_apply i)).setOf

theorem reads_live : Measurable (fun a => liveMass P.S P.C (cfg a)) :=
  measurable_measure_prodMk_left (left_joint P.S P.ok.target).setOf

theorem reads_danger : Measurable (fun a => danger P.S P.Ω P.C (cfg a)) := by
  have hd : MeasurableSet (outsiders P.S P.Ω P.C) :=
    (P.ok.domain.diff P.ok.target).inter (belt_open _ _).measurableSet
  have hi (i) := killers_joint (A := fun a => leftOver P.S P.C (cfg a))
    (B := fun a => leftOver P.S (outsiders P.S P.Ω P.C) (cfg a))
    P.S (left_joint P.S P.ok.target) (left_joint P.S hd) i
  exact Measurable.exists fun i => measurable_const.and
    (measurableSet_lt measurable_const (measurable_measure_prodMk_left
      (ν := iidArray poseMeasure i) (hi i))).mem

theorem reads_a : Measurable (fun a => P.A (cfg a)) :=
  P.reads_i.not.and ((measurableSet_lt measurable_const P.reads_live).mem.and P.reads_danger)

theorem reads_g : Measurable (fun a => P.G (cfg a)) :=
  P.reads_i.not.and ((measurableSet_lt measurable_const P.reads_live).mem.and P.reads_danger.not)

theorem reads_l : Measurable (fun a => P.L (cfg a)) :=
  P.reads_i.not.and (measurableSet_eq_fun P.reads_live measurable_const).mem

theorem reads_plus : Reads (observe (P.success n)) := by
  unfold success plus leftOver
  simp_rw [hit_thin]
  exact residual_meas _ (hit_borel P.ok.domain P.ok.target _ _ _ _) _

theorem reads_minus : Reads (observe (P.failure n)) := by
  unfold failure minus leftOver
  simp_rw [miss_thin]
  exact residual_meas _ (miss_borel P.ok.domain P.ok.target _ _ _ _) _

theorem unit_credit : UnitTest (observe P.credit) :=
  ⟨Measurable.ite P.reads_i.setOf measurable_const measurable_const,fun Y => (P.ranges 0 Y).1⟩

theorem unit_earn : UnitTest (observe (P.earn n)) :=
  ⟨Measurable.ite P.reads_g.setOf measurable_const
    (Measurable.ite P.reads_a.setOf (P.reads_plus n) measurable_const),
    fun Y => (P.ranges n Y).2.1⟩

theorem unit_lose : UnitTest (observe (P.lose n)) :=
  ⟨Measurable.ite P.reads_l.setOf measurable_const
    (Measurable.ite P.reads_a.setOf (P.reads_minus n) measurable_const),
    fun Y => (P.ranges n Y).2.2.1⟩

theorem unit_unresolved : UnitTest (observe (P.unresolved n)) :=
  ⟨Measurable.ite P.reads_a.setOf (((Reads.const 1).sub (P.reads_plus n)).sub (P.reads_minus n))
    measurable_const,fun Y => (P.ranges n Y).2.2.2.1⟩

theorem unit_top : UnitTest (observe (P.topHit n)) :=
  ⟨P.unit_credit.1.add (P.unit_earn n).1,fun Y => (P.ranges n Y).2.2.2.2.1⟩

theorem unit_other : UnitTest (observe (P.other n)) :=
  ⟨P.unit_credit.1.add (P.unit_lose n).1,fun Y => (P.ranges n Y).2.2.2.2.2⟩

end Panel

end RsaFormal.ForceFront.Positive
