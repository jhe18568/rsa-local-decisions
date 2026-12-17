import SoftShelteringPoissonRain.Positive.ScoreMeas

/-! # The old configuration needs just one more conflict layer than the new rain -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Panel
variable (P : Panel) (n : ℕ) {Y U : Set Pose}

def extent := P.r + max (2*P.d) ((2*n+1)*P.d)

def region := P.Ω ∩ around P.z (P.extent n)

theorem extent_zero : P.extent 0 = P.r + 2*P.d := by
  have := P.ok.distance
  rw [extent,max_eq_left (by push_cast; linarith)]

theorem extent_pos (hn : 1 ≤ n) : P.extent n = P.r + (2*n+1)*P.d := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [extent,max_eq_right (mul_le_mul_of_nonneg_right (by linarith) P.ok.distance)]

theorem extent_ge : P.r + 2*P.d ≤ P.extent n :=
  add_le_add le_rfl (le_max_left _ _)

theorem extent_ge' : P.r + (2*n+1)*P.d ≤ P.extent n :=
  add_le_add le_rfl (le_max_right _ _)

theorem in_root : P.C ⊆ P.region n :=
  subset_inter P.ok.subset (P.ok.encloses.trans (around_mono
    ((le_add_of_nonneg_right (mul_nonneg (by norm_num) P.ok.distance)).trans (P.extent_ge n))))

theorem agree_allowed (hy : Y ⊆ P.Ω) (hu : U ⊆ P.Ω)
    (he : ∀ p ∈ P.region n, p ∈ Y ↔ p ∈ U)
    {a : ℝ} (ha : a + P.d ≤ P.extent n) {p} (hp : p ∈ around P.z a) :
    p ∈ allowed P.S Y ↔ p ∈ allowed P.S U := by
  have hq q (hq : q ∈ P.Ω) (hc : P.S.collide p q) : q ∈ P.region n := by
    have h : euclid q.2 P.z ≤ P.d + a :=
      (euclid_tri _ p.2 _).trans (add_le_add (P.ok.reach (sym P.S hc)) hp)
    exact ⟨hq,h.trans ((add_comm _ _).trans_le ha)⟩
  rw [allowed_mem,allowed_mem]
  exact ⟨fun h q h' hc => h q ((he _ (hq q (hu h') hc)).mpr h') hc,
    fun h q h' hc => h q ((he _ (hq q (hy h') hc)).mp h') hc⟩

theorem same_thin {Q : Task} {a : ℝ} (hy : Y ⊆ P.Ω) (hu : U ⊆ P.Ω)
    (he : ∀ p ∈ P.region n, p ∈ Y ↔ p ∈ U) (ha : a+P.d ≤ P.extent n)
    (hr : ReadsPart (space (around P.z a)) (Q.cert P.S n)) :
    (Q.thin (allowed P.S Y)).mass P.S n = (Q.thin (allowed P.S U)).mass P.S n := by
  refine congrArg storm (Set.ext fun ω => ?_)
  simp only [mem_ofPred_eq,Task.cert_thin]
  apply hr.eq
  ext p
  simp only [mem_inter_iff,space,mem_preimage]
  exact and_congr_left fun hp => and_congr_right fun _ => P.agree_allowed n hy hu he ha hp

theorem success_local (hy : Y ⊆ P.Ω) (hu : U ⊆ P.Ω) (he : ∀ p ∈ P.region n, p ∈ Y ↔ p ∈ U) :
    P.success n Y = P.success n U := by
  unfold success plus leftOver
  rw [hit_thin,hit_thin]
  exact congrArg ENNReal.toReal (P.same_thin n hy hu he (by
    linarith only [P.extent_ge' n,P.ok.distance]) (hit_reads P.ok ⊤ n))

theorem failure_local (hy : Y ⊆ P.Ω) (hu : U ⊆ P.Ω) (he : ∀ p ∈ P.region n, p ∈ Y ↔ p ∈ U) :
    P.failure n Y = P.failure n U := by
  unfold failure minus leftOver
  rw [miss_thin,miss_thin]
  exact congrArg ENNReal.toReal (P.same_thin n hy hu he (by
    linarith only [P.extent_ge' n]) (miss_reads P.ok ⊤ n))

theorem classes (hy : Y ⊆ P.Ω) (hu : U ⊆ P.Ω) (he : ∀ p ∈ P.region n, p ∈ Y ↔ p ∈ U) :
    (P.I Y ↔ P.I U) ∧ (P.G Y ↔ P.G U) ∧ (P.L Y ↔ P.L U) ∧ (P.A Y ↔ P.A U) := by
  have hi : P.I Y ↔ P.I U :=
    ⟨fun ⟨p,hp,hc⟩ => ⟨p,(he p (P.in_root n hc)).mp hp,hc⟩,
      fun ⟨p,hp,hc⟩ => ⟨p,(he p (P.in_root n hc)).mpr hp,hc⟩⟩
  have hv : leftOver P.S P.C Y = leftOver P.S P.C U :=
    Set.ext fun _ => and_congr_right fun hp => P.agree_allowed n hy hu he
      (by linarith only [P.extent_ge n,P.ok.distance]) (P.ok.encloses hp)
  have hd : leftOver P.S (outsiders P.S P.Ω P.C) Y = leftOver P.S (outsiders P.S P.Ω P.C) U :=
    Set.ext fun _ => and_congr_right fun hp => P.agree_allowed n hy hu he
      (by linarith only [P.extent_ge n]) (P.ok.reach_out hp).2
  simp only [G,L,A,liveMass,danger,hi,hv,hd,iff_self,and_self]

theorem same (hy : Y ⊆ P.Ω) (hu : U ⊆ P.Ω) (he : ∀ p ∈ P.region n, p ∈ Y ↔ p ∈ U) :
    P.credit Y = P.credit U ∧ P.earn n Y = P.earn n U ∧ P.lose n Y = P.lose n U ∧
    P.unresolved n Y = P.unresolved n U ∧ P.topHit n Y = P.topHit n U ∧ P.other n Y = P.other n U := by
  obtain ⟨hi,hg,hl,ha⟩ := P.classes n hy hu he
  simp only [topHit,other,credit,earn,lose,unresolved,hi,hg,hl,ha,
    P.success_local n hy hu he,P.failure_local n hy hu he,and_self]

theorem local_readouts :
    LocalOn P.Ω (P.region n) (observe (P.earn n)) ∧
    LocalOn P.Ω (P.region n) (observe (P.lose n)) ∧
    LocalOn P.Ω (P.region n) (observe (P.unresolved n)) ∧
    LocalOn P.Ω (P.region n) (observe (P.topHit n)) ∧
    LocalOn P.Ω (P.region n) (observe (P.other n)) := by
  have h (Y U : State) (hy : ∀ p ∈ Y, p ∈ P.Ω) (hu : ∀ p ∈ U, p ∈ P.Ω) :=
    P.same n (Y := Y) (U := U) (fun _ => hy _) (fun _ => hu _)
  exact ⟨fun Y U hy hu he => (h Y U hy hu he).2.1,
    fun Y U hy hu he => (h Y U hy hu he).2.2.1,
    fun Y U hy hu he => (h Y U hy hu he).2.2.2.1,
    fun Y U hy hu he => (h Y U hy hu he).2.2.2.2.1,
    fun Y U hy hu he => (h Y U hy hu he).2.2.2.2.2⟩

end Panel

end RsaFormal.ForceFront.Positive
