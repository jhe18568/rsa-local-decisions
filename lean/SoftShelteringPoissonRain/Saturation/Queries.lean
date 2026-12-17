import SoftShelteringPoissonRain.Saturation.Interval

/-! # Joint measurability as the observed ground point varies -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

open Filter
namespace Ground
variable (S : Scene)

theorem C_meas : MeasurableSet {w : Point × Pose | w.2 ∈ (covers S w.1).C} :=
  (S.borel.preimage measurable_snd).inter (fiber_joint isOpen_interior.measurableSet)

/-- The quantification over possible covering poses causes no analytic
projection issue. For each fixed pose the joint test in (z,q) is open. -/
theorem belt_meas : IsOpen {w : Point × Pose | w.2 ∈ belt S (covers S w.1).C} := by
  have he : {w : Point × Pose | w.2 ∈ belt S (covers S w.1).C} =
      ⋃ p ∈ S.F, S.material p ×ˢ ban S p := by
    ext w
    exact ⟨fun ⟨p,⟨hp,hc⟩,h⟩ => mem_iUnion₂.mpr ⟨p,hp,hc,h⟩,
      fun h => (mem_iUnion₂.mp h).elim fun p ⟨hp,hc,h⟩ => ⟨p,⟨hp,hc⟩,h⟩⟩
  rw [he]
  apply isOpen_iUnion
  intro p
  refine isOpen_iUnion fun _ => IsOpen.prod ?_ ?_
  · rw [S.material_eq]
    exact isOpen_interior
  · exact S.open_collision.preimage (continuous_id.prodMk continuous_const)

theorem H_meas : MeasurableSet {w : Point × Pose | w.2 ∈ (covers S w.1).H} :=
  ((S.borel.preimage measurable_snd).diff (C_meas S)).inter (belt_meas S).measurableSet

theorem V_meas :
    MeasurableSet {w : (Point × CloudP) × Pose | w.2 ∈ (covers S w.1.1).V (cfg w.1.2)} :=
  ((C_meas S).preimage (measurable_fst.fst.prodMk measurable_snd)).inter
    ((free_joint S).preimage (measurable_fst.snd.prodMk measurable_snd))

theorem D_meas :
    MeasurableSet {w : (Point × CloudP) × Pose | w.2 ∈ (covers S w.1.1).D (cfg w.1.2)} :=
  ((H_meas S).preimage (measurable_fst.fst.prodMk measurable_snd)).inter
    ((free_joint S).preimage (measurable_fst.snd.prodMk measurable_snd))

theorem v_meas : Measurable (fun w : Point × CloudP => (covers S w.1).v (cfg w.2)) :=
  measurable_measure_prodMk_left (V_meas S)

theorem J_meas (n : ℕ) :
    Measurable (fun w : Point × CloudP => (covers S w.1).J (cfg w.2) n) := by
  let E := (Point × CloudP) × (Fin n → Pose)
  have hx (i : Fin n) : Measurable (fun w : E => w.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hv : MeasurableSet {w : E × Pose | w.2 ∈
      (covers S w.1.1.1).V (cfg w.1.1.2 ∪ cfg ⟨n,w.1.2⟩)} := by
    have he (w : E × Pose) :
        w.2 ∈ (covers S w.1.1.1).V (cfg w.1.1.2 ∪ cfg ⟨n,w.1.2⟩) ↔
        w.2 ∈ (covers S w.1.1.1).V (cfg w.1.1.2) ∧ ∀ i, ¬ S.collide w.2 (w.1.2 i) := by
      simp [Zone.V_join,cfg_mem]
    simp only [he]
    exact ((V_meas S).preimage (measurable_fst.fst.prodMk measurable_snd)).inter
      (Measurable.forall fun i => (hit_comp S measurable_snd
        ((hx i).comp measurable_fst)).compl.mem).setOf
  have ha : Measurable (fun w : E =>
      (covers S w.1.1).v (cfg w.1.2 ∪ cfg ⟨n,w.2⟩)) := measurable_measure_prodMk_left hv
  have hm : MeasurableSet {w : E | Zone.compatiblePoses S w.2} :=
    (Measurable.forall fun i => Measurable.forall fun j => Measurable.imp measurable_const
      (hit_comp S (hx i) (hx j)).compl.mem).setOf
  have hw : MeasurableSet {w : E | w.2 ∈ (covers S w.1.1).witness (cfg w.1.2) n} :=
    (Measurable.forall fun i => (D_meas S).mem.comp
      (measurable_fst.prodMk (hx i))).setOf.inter (hm.inter
        (measurableSet_eq_fun ha measurable_const))
  exact measurable_measure_prodMk_left hw

theorem hit_meas : Measurable (fun w : Point × CloudP => (covers S w.1).hit (cfg w.2)) := by
  have he (w : Point × CloudP) : (covers S w.1).hit (cfg w.2) ↔
      ∃ i, w.2.2 i ∈ (covers S w.1).C := by simp [Zone.hit,cfg_mem]
  refine (show MeasurableSet {w : Point × CloudP | (covers S w.1).hit (cfg w.2)} from ?_).mem
  simp only [he]
  apply measurable_cloud_sections
  intro n
  exact (Measurable.exists fun i : Fin n =>
    (C_meas S).mem.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).setOf

theorem threat_meas :
    Measurable (fun w : Point × CloudP => (covers S w.1).threat (cfg w.2)) :=
  Measurable.exists fun n => measurable_const.and (measurableSet_lt measurable_const (J_meas S n)).mem

def Joint (g : Point → Test) :=
  Measurable (fun w : Point × CloudP => g w.1 (cfg w.2))

theorem hit : Joint (fun z => Zone.event (covers S z).I) :=
  Measurable.ite (hit_meas S).setOf measurable_const measurable_const

theorem gain : Joint (fun z => Zone.event (covers S z).G) :=
  Measurable.ite ((measurableSet_lt measurable_const (v_meas S)).inter
    (threat_meas S).not.setOf) measurable_const measurable_const

theorem loss : Joint (fun z => Zone.event (covers S z).L) :=
  Measurable.ite ((hit_meas S).not.setOf.inter (measurableSet_eq_fun (v_meas S)
    measurable_const)) measurable_const measurable_const

theorem undecided : Joint (fun z => Zone.event (covers S z).A) :=
  Measurable.ite ((measurableSet_lt measurable_const (v_meas S)).inter
    (threat_meas S).setOf) measurable_const measurable_const

theorem Joint.exact {f : Point → Test} (h : Joint f) :
    Measurable (fun z => P S (f z)) :=
  (Measurable.comp (g := fun w : Point × CloudP => f w.1 (cfg w.2))
    h (measurable_fst.prodMk ((poses_meas.comp S.rsa_meas).comp
      (measurable_snd (α := Point))))).stronglyMeasurable.integral_prod_right'.measurable

theorem Joint.midpoint {f : Point → Test} (h : Joint f) (l : Cells) :
    Measurable (fun z => Qf S l (f z)) := by
  have hm : Measurable (fun w : Point × Rain =>
      densityAt S.window univ w.2 * f w.1 (out w.2)) :=
    ((densityAt_meas S.window MeasurableSet.univ).comp measurable_snd).mul
      (Measurable.comp (g := fun w : Point × CloudP => f w.1 (cfg w.2))
        h (measurable_fst.prodMk (poses_meas.comp measurable_snd)))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

end Ground
end RsaFormal.ForceFront.Saturation
