import SoftShelteringPoissonRain.Late.Domain

/-! # Two conflict layers for deciding the fate of a target -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

/-- A measurable clique. The canonical instance below uses the true
interior of the rigid material. The surrounding scene is a bounded
observation window, not necessarily the whole deposition domain. -/
structure Zone (S : Scene) where
  C : Set Pose
  meas : MeasurableSet C
  sub : C ⊆ S.F
  clique : ∀ p ∈ C, ∀ q ∈ C, S.collide p q

def covers (S : Scene) (z : Point) : Zone S where
  C := S.F ∩ fiber (interior S.K) z
  meas := S.borel.inter (fiber_meas isOpen_interior.measurableSet z)
  sub := inter_subset_left
  clique _ hp _ hq := not_disjoint_iff.mpr ⟨z,hp.2,hq.2⟩

def belt (S : Scene) (A : Set Pose) := {p | ∃ q ∈ A, S.collide p q}

theorem belt_open (S : Scene) (A : Set Pose) : IsOpen (belt S A) := by
  have he : belt S A = ⋃ q ∈ A, ban S q := by ext; simp [belt,ban]
  rw [he]
  exact isOpen_iUnion fun q => isOpen_iUnion fun _ =>
    S.open_collision.preimage (continuous_id.prodMk continuous_const)

namespace Zone
variable {S : Scene} (Z : Zone S) {Y U : State}

def H := (S.F \ Z.C) ∩ belt S Z.C

def W := Z.C ∪ Z.H ∪ (S.F ∩ belt S Z.H)

def V (Y : State) := Z.C ∩ free S Y

def D (Y : State) := Z.H ∩ free S Y

def v (Y : State) := S.window.μ (Z.V Y)

def hit (Y : State) := ∃ p ∈ Y, p ∈ Z.C

theorem H_meas : MeasurableSet Z.H :=
  (S.borel.diff Z.meas).inter (belt_open S Z.C).measurableSet

theorem W_meas : MeasurableSet Z.W :=
  (Z.meas.union Z.H_meas).union (S.borel.inter (belt_open S Z.H).measurableSet)

theorem H_sub : Z.H ⊆ S.F := fun _ hp => hp.1.1

theorem W_sub : Z.W ⊆ S.F :=
  union_subset (union_subset Z.sub Z.H_sub) inter_subset_left

theorem C_in : Z.C ⊆ Z.W := subset_union_left.trans subset_union_left

theorem H_in : Z.H ⊆ Z.W := subset_union_right.trans subset_union_left

theorem H_out {p} (hp : p ∈ Z.H) : p ∉ Z.C := hp.1.2

theorem neighbor {p q} (hp : p ∈ Z.C) (hq : q ∈ S.F) (hc : S.collide p q) :
    q ∈ Z.C ∪ Z.H := by
  by_cases h : q ∈ Z.C
  · exact .inl h
  · exact .inr ⟨⟨hq,h⟩,p,hp,sym S hc⟩

theorem guard {p q} (hp : p ∈ Z.C ∪ Z.H) (hq : q ∈ S.F) (hc : S.collide p q) :
    q ∈ Z.W := hp.elim (fun h => .inl (Z.neighbor h hq hc))
      (fun h => .inr ⟨hq,p,h,sym S hc⟩)

theorem V_meas (Y : State) : MeasurableSet (Z.V Y) := Z.meas.inter (free_meas S Y)

theorem D_meas (Y : State) : MeasurableSet (Z.D Y) := Z.H_meas.inter (free_meas S Y)

theorem hit_closed (h : Z.hit Y) : Z.v Y = 0 := by
  obtain ⟨q,hq,hc⟩ := h
  have he : Z.V Y = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp =>
    hp.2.2 q hq (Z.clique p hp.1 q hc)
  rw [v,he,measure_empty]

theorem V_anti (h : Y ⊆ U) : Z.V U ⊆ Z.V Y := by
  rintro p ⟨hp,hf,hs⟩
  exact ⟨hp,hf,fun q hq => hs q (h hq)⟩

theorem v_anti (h : Y ⊆ U) : Z.v U ≤ Z.v Y := measure_mono (Z.V_anti h)

theorem V_join (Y U : State) :
    Z.V (Y ∪ U) = {p ∈ Z.V Y | ∀ q ∈ U, ¬ S.collide p q} := by
  ext p
  simp only [V,mem_inter_iff,free,mem_ofPred_eq,Finset.mem_union]
  grind

theorem hit_joint : MeasurableSet {a : CloudP | Z.hit (cfg a)} := by
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  have he (x : Fin n → Pose) : Z.hit (cfg ⟨_,x⟩) ↔ ∃ i, x i ∈ Z.C := by
    simp [hit,cfg_mem]
  change MeasurableSet {x : Fin n → Pose | Z.hit (cfg ⟨_,x⟩)}
  simp only [he]
  exact (Measurable.exists fun i => Z.meas.mem.comp (measurable_pi_apply i)).setOf

theorem V_joint : MeasurableSet {z : CloudP × Pose | z.2 ∈ Z.V (cfg z.1)} :=
  (Z.meas.preimage measurable_snd).inter (free_joint S)

theorem D_joint : MeasurableSet {z : CloudP × Pose | z.2 ∈ Z.D (cfg z.1)} :=
  (Z.H_meas.preimage measurable_snd).inter (free_joint S)

theorem v_meas : Measurable (fun a : CloudP => Z.v (cfg a)) :=
  measurable_measure_prodMk_left Z.V_joint

theorem hit_local (he : ∀ p ∈ Z.W, p ∈ Y ↔ p ∈ U) : Z.hit Y ↔ Z.hit U := by
  exact ⟨fun ⟨p,hp,hc⟩ => ⟨p,(he p (Z.C_in hc)).mp hp,hc⟩,
    fun ⟨p,hp,hc⟩ => ⟨p,(he p (Z.C_in hc)).mpr hp,hc⟩⟩

theorem local_free (hy : ∀ p ∈ Y, p ∈ S.F) (hu : ∀ p ∈ U, p ∈ S.F)
    (he : ∀ p ∈ Z.W, p ∈ Y ↔ p ∈ U) {p} (hp : p ∈ Z.C ∪ Z.H) :
    p ∈ free S Y ↔ p ∈ free S U := by
  exact and_congr_right fun _ =>
    ⟨fun h q hq hc => h q ((he _ (Z.guard hp (hu _ hq) hc)).mpr hq) hc,
      fun h q hq hc => h q ((he _ (Z.guard hp (hy _ hq) hc)).mp hq) hc⟩

theorem local_VD (hy : ∀ p ∈ Y, p ∈ S.F) (hu : ∀ p ∈ U, p ∈ S.F)
    (he : ∀ p ∈ Z.W, p ∈ Y ↔ p ∈ U) : Z.V Y = Z.V U ∧ Z.D Y = Z.D U := by
  exact ⟨Set.ext fun _ => and_congr_right fun hp => Z.local_free hy hu he (.inl hp),
    Set.ext fun _ => and_congr_right fun hp => Z.local_free hy hu he (.inr hp)⟩

end Zone
end RsaFormal.ForceFront.Saturation
