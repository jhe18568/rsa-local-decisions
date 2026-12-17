import SoftShelteringPoissonRain.Positive.Disks.Negative

/-! # A moving radius-two window centered on the first hit -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Round
open Disk Real
variable {S : Scene} {z : Point} {p q : Pose} {s t : ℝ}

def guard (S : Scene) (z : Point) (p : Pose) (t : ℝ) :=
  afterFirst S plane (ball z (1/2)) ⊤ p.2 0 1 (p,t)

def annulus (p : Pose) := win p.2 2 \ ball p.2 1

def lens (p q : Pose) := poseMeasure.real (ball p.2 1 ∩ ball q.2 1)

def U (p q : Pose) := 4*π + extra p.2 2 q

theorem U_pos (p q) : 0 < U p q :=
  add_pos_of_pos_of_nonneg (by positivity) measureReal_nonneg

theorem annulus_meas (p) : MeasurableSet (annulus p) :=
  (win_compact _ _).measurableSet.diff (ball_meas _ _)

theorem guard_borel (S : Scene) (z p t) : (guard S z p t).Borel :=
  (hit_borel plane_meas (ball_meas _ _) ⊤ p.2 0 1).next S _

theorem guard_valid (S : Scene) (z p t) : (guard S z p t).Valid := Task.next_valid _ _ _

theorem guard_region (h : S.K = K) (hp : p ∈ ball z (1/2)) (t : ℝ) :
    (guard S z p t).D = plane \ ball p.2 1 ∧
    (guard S z p t).V = annulus p ∧
    (guard S z p t).A = deadline (ball p.2 1) t := by
  have hd := first_free S plane (ball z (1/2)) ⊤ p.2 0 1 (p,t)
  have ht := first_test S plane (ball z (1/2)) ⊤ p.2 0 1 (p,t)
  rw [first_competitors h hp] at hd ht
  refine ⟨hd,?_,ht⟩
  change (afterFirst S plane (ball z (1/2)) ⊤ p.2 0 1 (p,t)).D ∩
    around p.2 (span 0 1 (0+1)) = _
  rw [hd,show span 0 1 (0+1) = 2 by norm_num [span]]
  ext a
  simp only [annulus,Set.mem_sdiff,mem_inter_iff,plane,win,around,mem_prod,mem_preimage,mem_univ,and_true]
  tauto

theorem guard_union (h : S.K = K) (hp : p ∈ ball z (1/2)) (t q s) :
    ball p.2 1 ∪ (guard S z p t).layer S (singletonRow (q,s)) =
      win p.2 2 ∪ wing p.2 2 q := by
  obtain ⟨hd,hv,_⟩ := guard_region h hp t
  rw [Task.layer,hd,hv]
  have he : ball p.2 1 ⊆ win p.2 2 :=
    fun _ ht => ⟨ht.1.1,ht.2.le.trans (by norm_num : (1:ℝ) ≤ 2)⟩
  ext y
  have hy := @he y
  simp only [annulus,wing,← ban_eq h q,singletonRow,mem_union,Set.mem_sdiff,mem_inter_iff,
    mem_ofPred_eq,ban,exists_const]
  tauto

theorem guard_rate (h : S.K = K) (hp : p ∈ ball z (1/2)) (t q s) :
    π + poseMeasure.real ((guard S z p t).layer S (singletonRow (q,s))) = U p q := by
  let D := (guard S z p t).layer S (singletonRow (q,s))
  have hd : Disjoint (ball p.2 1) D := by
    have hs := Task.layer_sub (guard_valid S z p t) S (singletonRow (q,s))
    rw [(guard_region h hp t).1] at hs
    exact Set.disjoint_left.mpr fun _ hy hx => (hs hx).2 hy
  have hm : MeasurableSet D := by
    have hh := guard_borel S z p t
    exact hh.localSet.union (hh.domain.inter (Measurable.exists fun i =>
      (ban_meas S ((singletonRow (q,s)) i).1).mem).setOf)
  have hf : poseMeasure (win p.2 2) ≠ ⊤ := (win_compact _ _).measure_lt_top.ne
  have hx : poseMeasure D ≠ ⊤ := by
    apply layer_finite
    rw [(guard_region h hp t).2.1]
    exact measure_ne_top_of_subset sdiff_subset hf
  have he := measureReal_union hd hm ((ball_mass _ zero_le_one).trans_ne ENNReal.ofReal_ne_top) hx
  unfold D at he
  rw [guard_union h hp,measureReal_union (wing_disjoint _ _ _) (wing_meas _ _ _) hf
    (wing_fin _ _ _),ball_real _ zero_le_one,one_pow,mul_one] at he
  have hu : poseMeasure.real (win p.2 2) = 4*π := by
    rw [measureReal_def,win_mass _ (by norm_num),ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [hu] at he
  exact he.symm

theorem lens_diff (h : S.K = K) (p q) :
    poseMeasure.real (ball p.2 1 \ ban S q) = π - lens p q := by
  let B := ball p.2 1 ∩ ball q.2 1
  have he : ball p.2 1 \ ban S q = ball p.2 1 \ B := by
    unfold B
    rw [← ban_eq h q]
    ext y
    simp only [Set.mem_sdiff,mem_inter_iff]
    exact and_congr_right fun hy => by simp only [hy,hy.1,true_and]
  rw [he,measureReal_sdiff (show B ⊆ ball p.2 1 from inter_subset_left)
    ((ball_meas _ _).inter (ball_meas _ _)) ((ball_mass _ zero_le_one).trans_ne ENNReal.ofReal_ne_top),
    ball_real _ zero_le_one,one_pow,mul_one]
  rfl

theorem lens_lt (h : S.K = K) (hq : q ∈ annulus p) : lens p q < π := by
  have he : 1 ≤ euclid q.2 p.2 := le_of_not_gt fun he => hq.2 ⟨⟨hq.1.1,trivial⟩,he⟩
  have hp := single_open h (show 1/2 < euclid q.2 p.2 by linarith)
  have hv : 0 < poseMeasure (ball p.2 1 \ ban S q) :=
    hp.trans_le (measure_mono fun _ h => ⟨⟨h.1.1,h.1.2.trans (by norm_num)⟩,h.2 0⟩)
  rw [← sub_pos,← lens_diff h]
  exact ENNReal.toReal_pos hv.ne' (measure_ne_top_of_subset sdiff_subset
    ((ball_mass _ zero_le_one).trans_ne ENNReal.ofReal_ne_top))

end Round

end RsaFormal.ForceFront.Positive
