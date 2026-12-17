import SoftShelteringPoissonRain.Saturation.Packing
import SoftShelteringPoissonRain.Saturation.Fate

/-! # The empty prefix, diameter-one disks and genuine translation windows -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

open SoftSheltering

theorem fresh_zero (Ω : Set Pose) : fresh Ω 0 = law Ω := by
  have h : (intensity Ω).restrict (earlier 0)ᶜ = intensity Ω := by
    rw [intensity,Measure.restrict_restrict (earlier_meas 0).compl,
      inter_eq_self_of_subset_right]
    exact fun p hp => (show 0 < p.2 from hp.2).not_gt
  simp only [fresh,law,h]

theorem Zone.initial {S : Scene} (Z : Zone S) {Ω} (hΩ : MeasurableSet Ω) (he : Z.Encloses Ω) :
    Z.Fate ∅ (Z.terminal Ω) := by
  let x : Sample := fun _ => ⟨0,Fin.elim0⟩
  have hx : raw x = ∅ := by ext; simp [x,raw,pts]
  have h : RegularRain S Ω (raw x) := by
    rw [hx]
    exact ⟨fun _ h => h.elim,Set.injOn_empty _,empty_subset _⟩
  have hh := Z.fixed_fate hΩ he (t := 0) le_rfl (x := x) (hx.subset.trans (empty_subset _)) h
  have e₁ : seen S (raw x) = ∅ := by
    ext p
    rw [seen_mem h,hx]
    simp [winnersAt]
  have e₂ : positions S (raw x) = ∅ := by simp [hx,positions,winnersAt]
  have e₃ : Z.next ∅ = {ω | struck S Z.C (raw ω)} := by
    have eq : legalFuture S ∅ = univ := by ext; simp [legalFuture]
    simp only [Zone.next,eq,inter_univ]
  rwa [e₁,e₂,Zone.chance,fresh_zero,e₃,← Z.terminal_probability hΩ] at hh

theorem Zone.V_empty {S : Scene} (Z : Zone S) : Z.V ∅ = Z.C := by
  rw [Zone.V,free_empty,inter_eq_self_of_subset_left Z.sub]

theorem Zone.D_empty {S : Scene} (Z : Zone S) : Z.D ∅ = Z.H := by
  rw [Zone.D,free_empty,inter_eq_self_of_subset_left Z.H_sub]

theorem Zone.initial_volume {S : Scene} (Z : Zone S) :
    Z.v ∅ = poseMeasure Z.C := by rw [Zone.v,Z.V_empty,local_measure Z.sub]

namespace Disk

def K := roundDisk 0 (1/2)

theorem compact : IsCompact K := disk_compact _ _

theorem solid : (interior K).Nonempty := by
  rw [K,disk_int _ (by norm_num)]
  exact ⟨0,by simp [euclid]⟩

theorem covers_iff {S : Scene} (hs : S.K = K) (p : Pose) (z : Point) :
    z ∈ S.material p ↔ euclid z p.2 < 1/2 := by
  have hm : (poseMotion p).apply 0 = p.2 := by simp [poseMotion,RigidMotion2D.apply]
  rw [S.material_iff,hs,K,disk_int _ (by norm_num),mem_ofPred_eq,← euclid_rigid (poseMotion p),
    RigidMotion2D.apply_apply_inv,hm]

def midpoint (x y : Point) : Point := ((x.1+y.1)/2,(x.2+y.2)/2)

theorem midpoint_left (x y : Point) :
    euclid (midpoint x y) x = euclid x y / 2 := by
  rw [← sq_eq_sq₀ (euclid_nn _ _) (div_nonneg (euclid_nn _ _) (by norm_num)),
    div_pow,euclid_sq,euclid_sq]
  simp only [midpoint]
  ring

theorem collision {S : Scene} (hs : S.K = K) (p q : Pose) :
    S.collide p q ↔ euclid p.2 q.2 < 1 := by
  rw [Scene.collide,not_disjoint_iff]
  constructor
  · rintro ⟨z,hp,hq⟩
    have hx := (covers_iff hs p z).mp hp
    have hy := (covers_iff hs q z).mp hq
    exact (euclid_tri _ z _).trans_lt (by rw [euclid_sym _ z]; linarith)
  · intro h
    have he : midpoint p.2 q.2 = midpoint q.2 p.2 := by simp [midpoint,add_comm]
    refine ⟨midpoint p.2 q.2,(covers_iff hs _ _).mpr ?_,(covers_iff hs _ _).mpr ?_⟩
    · rw [midpoint_left]; linarith
    · rw [he,midpoint_left,euclid_sym q.2]; linarith

def win (z : Point) (r : ℝ) := Icc (0:ℝ) (2*Real.pi) ×ˢ roundDisk z r

theorem win_compact (z : Point) (r : ℝ) : IsCompact (win z r) :=
  isCompact_Icc.prod (disk_compact _ _)

theorem angle_mass : orientMeasure (Icc 0 (2*Real.pi)) = 1 := by
  have he := measure_univ (μ := orientMeasure)
  unfold orientMeasure at he ⊢
  rw [Measure.smul_apply,Measure.restrict_apply measurableSet_Icc,inter_self]
  rwa [Measure.smul_apply,Measure.restrict_apply_univ] at he

theorem win_mass (z : Point) {r} (hr : 0 ≤ r) :
    poseMeasure (win z r) = ENNReal.ofReal (Real.pi*r^2) := by
  rw [poseMeasure,win,Measure.prod_prod,angle_mass,one_mul,disk_mass _ hr]

theorem win_pos (z : Point) {r} (hr : 0 < r) : 0 < poseMeasure (win z r) := by
  rw [win_mass _ hr.le]
  exact ENNReal.ofReal_pos.mpr (by positivity)

theorem tangent_null (z : Point) (r : ℝ) :
    poseMeasure {p : Pose | euclid p.2 z = r} = 0 := by
  have he : {p : Pose | euclid p.2 z = r} = (univ : Set ℝ) ×ˢ {p | euclid p z = r} := by ext; simp
  rw [he,poseMeasure,Measure.prod_prod,disk_boundary,mul_zero]

end Disk

end RsaFormal.ForceFront.Saturation
