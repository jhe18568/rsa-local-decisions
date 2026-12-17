import SoftShelteringPoissonRain.Saturation.Zone

/-! # Joint blocking is a volume test in the full product of poses -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

namespace Zone
variable {S : Scene} (Z : Zone S) {Y U : State} {n : ℕ}

def compatiblePoses (S : Scene) (x : Fin n → Pose) := ∀ i j, i ≠ j → ¬ S.collide (x i) (x j)

/-- A labelled list of mutually compatible outsiders killing all but a
null part of the target. The list itself can have probability zero. -/
def witness (Y : State) (n : ℕ) : Set (Fin n → Pose) :=
  {x | (∀ i, x i ∈ Z.D Y) ∧ compatiblePoses S x ∧ Z.v (Y ∪ cfg ⟨n,x⟩) = 0}

def J (Y : State) (n : ℕ) := iidArray S.window.μ n (Z.witness Y n)

def threat (Y : State) := ∃ n > 0, 0 < Z.J Y n

theorem witness_joint (n : ℕ) :
    MeasurableSet {w : CloudP × (Fin n → Pose) | w.2 ∈ Z.witness (cfg w.1) n} := by
  have hx (i : Fin n) : Measurable (fun w : CloudP × (Fin n → Pose) => w.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hv : MeasurableSet {w : (CloudP × (Fin n → Pose)) × Pose |
      w.2 ∈ Z.V (cfg w.1.1 ∪ cfg ⟨n,w.1.2⟩)} := by
    have he (w : (CloudP × (Fin n → Pose)) × Pose) :
        w.2 ∈ Z.V (cfg w.1.1 ∪ cfg ⟨n,w.1.2⟩) ↔
        w.2 ∈ Z.V (cfg w.1.1) ∧ ∀ i, ¬ S.collide w.2 (w.1.2 i) := by
      simp [V_join,cfg_mem]
    simp only [he]
    exact (Z.V_joint.preimage (measurable_fst.fst.prodMk measurable_snd)).inter
      (Measurable.forall fun i => (hit_comp S measurable_snd
        ((hx i).comp measurable_fst)).compl.mem).setOf
  have ha : Measurable (fun w : CloudP × (Fin n → Pose) =>
      Z.v (cfg w.1 ∪ cfg ⟨n,w.2⟩)) := measurable_measure_prodMk_left hv
  have hm : MeasurableSet {w : CloudP × (Fin n → Pose) | compatiblePoses S w.2} :=
    (Measurable.forall fun i => Measurable.forall fun j => Measurable.imp measurable_const
      (hit_comp S (hx i) (hx j)).compl.mem).setOf
  exact (Measurable.forall fun i => Z.D_joint.mem.comp
    (measurable_fst.prodMk (hx i))).setOf.inter (hm.inter
      (measurableSet_eq_fun ha measurable_const))

theorem witness_meas (Y : State) (n : ℕ) : MeasurableSet (Z.witness Y n) := by
  obtain ⟨a,rfl⟩ := cfg_exists Y
  have h := (Z.witness_joint n).preimage (measurable_prodMk_left (x := a))
  simpa only [preimage_ofPred_eq, ofPred_mem_eq] using h

theorem J_meas (n : ℕ) : Measurable (fun a => Z.J (cfg a) n) :=
  measurable_measure_prodMk_left (Z.witness_joint n)

theorem threat_meas : MeasurableSet {a | Z.threat (cfg a)} :=
  (Measurable.exists fun n => measurable_const.and
    (measurableSet_lt measurable_const (Z.J_meas n)).mem).setOf

theorem J_congr (hv : Z.V Y = Z.V U) (hd : Z.D Y = Z.D U) (n : ℕ) :
    Z.J Y n = Z.J U n := by
  have he : Z.witness Y n = Z.witness U n := by
    ext x
    simp only [witness,mem_ofPred_eq,hd,v,V_join,hv]
  rw [J,J,he]

theorem D_positive (h : Z.threat Y) : 0 < S.window.μ (Z.D Y) := by
  obtain ⟨n,hn,hj⟩ := h
  by_contra! h
  let i : Fin n := ⟨0,hn⟩
  have he : Z.witness Y n ⊆ Function.eval i ⁻¹' Z.D Y := fun _ hx => hx.1 i
  exact hj.ne' (measure_mono_null he (Measure.pi_eval_preimage_null _ (nonpos_iff_eq_zero.mp h)))

theorem witness_cap {M : ℕ}
    (hc : ∀ (j : ℕ) (x : Fin j → Pose), (∀ i, x i ∈ Z.H) → compatiblePoses S x → j ≤ M)
    (hn : M < n) : Z.J Y n = 0 := by
  apply measure_mono_null (t := ∅) _ measure_empty
  exact fun x hx => (hn.not_ge (hc n x (fun i => (hx.1 i).1) hx.2.1)).elim

theorem finite_search :
    ∃ M : ℕ, ∀ Y, Z.threat Y ↔ ∃ n, 1 ≤ n ∧ n ≤ M ∧ 0 < Z.J Y n := by
  obtain ⟨M,hM⟩ := S.packing
  have hc (j : ℕ) (x : Fin j → Pose) (hx : ∀ i, x i ∈ Z.H) (hk : compatiblePoses S x) :
      j ≤ M := hM ⟨j,fun i => (x i,0)⟩ hk (fun i => Z.H_sub (hx i))
  refine ⟨M,fun Y => ⟨?_,?_⟩⟩
  · rintro ⟨n,hn,h⟩
    exact ⟨n,hn,le_of_not_gt (fun h' => h.ne' (Z.witness_cap hc h')),h⟩
  · rintro ⟨n,hn,_,h⟩
    exact ⟨n,hn,h⟩


def I : Set State := {Y | Z.hit Y}
def L : Set State := {Y | ¬ Z.hit Y ∧ Z.v Y = 0}
def G : Set State := {Y | 0 < Z.v Y ∧ ¬ Z.threat Y}
def A : Set State := {Y | 0 < Z.v Y ∧ Z.threat Y}

def event (B : Set State) : Test := B.indicator 1

theorem I_meas : MeasurableSet (cfg ⁻¹' Z.I) := Z.hit_joint

theorem L_meas : MeasurableSet (cfg ⁻¹' Z.L) :=
  Z.hit_joint.compl.inter (measurableSet_eq_fun Z.v_meas measurable_const)

theorem G_meas : MeasurableSet (cfg ⁻¹' Z.G) :=
  (measurableSet_lt measurable_const Z.v_meas).inter Z.threat_meas.compl

theorem A_meas : MeasurableSet (cfg ⁻¹' Z.A) :=
  (measurableSet_lt measurable_const Z.v_meas).inter Z.threat_meas

theorem event_unit {B : Set State} (hb : MeasurableSet (cfg ⁻¹' B)) : UnitTest (event B) :=
  ⟨measurable_one.indicator hb,fun Y => by by_cases h : Y ∈ B <;> simp [event,indicator,h]⟩

theorem classes_local (hy : ∀ p ∈ Y, p ∈ S.F) (hu : ∀ p ∈ U, p ∈ S.F)
    (he : ∀ p ∈ Z.W, p ∈ Y ↔ p ∈ U) :
    (Y ∈ Z.I ↔ U ∈ Z.I) ∧ (Y ∈ Z.G ↔ U ∈ Z.G) ∧
    (Y ∈ Z.L ↔ U ∈ Z.L) ∧ (Y ∈ Z.A ↔ U ∈ Z.A) := by
  obtain ⟨hv,hd⟩ := Z.local_VD hy hu he
  simp only [I,G,L,A,mem_ofPred_eq,Z.hit_local he,v,hv,threat,Z.J_congr hv hd,and_self]

theorem sum_one (Y : State) :
    event Z.I Y + event Z.G Y + event Z.L Y + event Z.A Y = 1 := by
  by_cases hh : Z.hit Y
  · simp [event,I,G,L,A,indicator,hh,Z.hit_closed hh]
  rcases eq_zero_or_pos (Z.v Y) with he | he
  · simp [event,I,G,L,A,indicator,hh,he]
  · by_cases h : Z.threat Y <;> simp [event,I,G,L,A,indicator,hh,he,h,he.ne']

end Zone
end RsaFormal.ForceFront.Saturation
