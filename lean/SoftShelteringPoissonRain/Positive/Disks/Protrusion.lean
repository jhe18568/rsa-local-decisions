import SoftShelteringPoissonRain.Positive.Disks.MissCost

/-! # The sum of the two outside areas in the disk miss branch -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Round
open Real Disk
variable {S : Scene} {z : Point} {x : RowT 2} {a : vector 2}

def wing (z : Point) (r : ℝ) (p : Pose) := ball p.2 1 \ win z r

def extra (z : Point) (r : ℝ) (p : Pose) := poseMeasure.real (wing z r p)

def L (z : Point) (a : vector 2) := 9*π/4 + extra z (3/2) (a 0) + extra z (3/2) (a 1)

theorem wing_meas (z r p) : MeasurableSet (wing z r p) :=
  (ball_meas _ _).diff (win_compact _ _).measurableSet

theorem wing_fin (z r p) : poseMeasure (wing z r p) ≠ ⊤ :=
  (win_compact _ _).isBounded.measure_lt_top.ne |> measure_ne_top_of_subset
    (sdiff_subset.trans (ball_sub p.2 1))

theorem wing_disjoint (z r p) : Disjoint (win z r) (wing z r p) :=
  Set.disjoint_left.mpr fun _ hp h => h.2 hp

theorem L_gt (z a) : π < L z a := by
  have hp (i) : 0 ≤ extra z (3/2) (a i) := measureReal_nonneg
  unfold L
  linarith [pi_pos,hp 0,hp 1]

theorem loss_region (h : S.K = K) (z : Point) (x : RowT 2) :
    ball z (1/2) ∪ (failQ z).layer S x =
      (win z (3/2) ∪ wing z (3/2) (x 0).1) ∪ wing z (3/2) (x 1).1 := by
  have he : ball z (1/2) ⊆ win z (3/2) :=
    fun _ hp => ⟨hp.1.1,hp.2.le.trans (by norm_num : (1:ℝ)/2 ≤ 3/2)⟩
  have hv : (failQ z).V = win z (3/2) \ ball z (1/2) := by
    ext p
    simp only [failQ,miss,around,mem_inter_iff,Set.mem_sdiff,plane,mem_prod,win,mem_preimage,
      show (1:ℝ)/2+1=3/2 by norm_num,mem_univ,and_true]
    tauto
  have h' (p : Pose) : ball p.2 1 = plane ∩ ban S p := (ban_eq h p).symm
  ext p
  have hs : p ∈ win z (3/2) → p ∈ plane := fun hp => ⟨hp.1,trivial⟩
  have hb : p ∈ ball z (1/2) → p ∈ win z (3/2) := fun hp => he hp
  simp only [Task.layer,hv,wing,h',mem_union,Set.mem_sdiff,mem_ofPred_eq,mem_inter_iff]
  change (p ∈ ball z (1/2) ∨ (p ∈ win z (3/2) ∧ p ∉ ball z (1/2)) ∨
    (p ∈ plane ∧ p ∉ ball z (1/2)) ∧ (∃ i : Fin 2, S.collide p (x i).1)) ↔ _
  simp only [Fin.exists_fin_two,ban,mem_ofPred_eq]
  tauto

theorem loss_rate (h : S.K = K) (hz : poseMeasure (residual S (ball z (1/2)) (range x)) = 0) :
    poseMeasure.real (ball z (1/2) ∪ (failQ z).layer S x) = L z (sites x) := by
  rw [residual_sites] at hz
  have h₁ := wing_disjoint z (3/2) (x 0).1
  have h₂ : Disjoint (win z (3/2) ∪ wing z (3/2) (x 0).1) (wing z (3/2) (x 1).1) :=
    disjoint_union_left.mpr ⟨wing_disjoint _ _ _,protrusions h hz⟩
  have hf : poseMeasure (win z (3/2)) ≠ ⊤ := (win_compact _ _).measure_lt_top.ne
  have hu := ((measure_union_le _ _).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hf.lt_top,(wing_fin z (3/2) (x 0).1).lt_top⟩)).ne
  rw [loss_region h,measureReal_union h₂ (wing_meas _ _ _) hu (wing_fin _ _ _),
    measureReal_union h₁ (wing_meas _ _ _) hf (wing_fin _ _ _)]
  have he : poseMeasure.real (win z (3/2)) = 9*π/4 := by
    rw [measureReal_def,win_mass z (by norm_num),ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [he]; rfl

theorem loss_rate_after (h : S.K = K) (hz : poseMeasure (residual S (ball z (1/2)) (range x)) = 0) :
    poseMeasure.real ((ball z (1/2) ∪ (failQ z).layer S x) \ ban S (x 0).1) =
      L z (sites x) - π := by
  let D := ball z (1/2) ∪ (failQ z).layer S x
  have hs : D ⊆ plane :=
    union_subset (fun _ h => h.1)
      ((Task.layer_sub ((setup h z).negative ⊤).valid S x).trans sdiff_subset)
  have he : D \ ban S (x 0).1 = D \ ball (x 0).1.2 1 := by
    rw [← ban_eq h]; ext p
    simp only [Set.mem_sdiff,mem_inter_iff]
    exact and_congr_right fun hp => by simp [hs hp]
  have hi : ball (x 0).1.2 1 ⊆ D := by
    unfold D
    rw [loss_region h]
    intro p hp
    exact .inl (or_iff_not_imp_left.mpr fun hn => ⟨hp,hn⟩)
  have hf := (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
    ⟨(setup h z).bounded.measure_lt_top (μ := poseMeasure),
      (layer_finite S ((setup h z).negative ⊤ |>.bounded plane_turns).measure_lt_top.ne x).lt_top⟩)
  change poseMeasure.real (D \ _) = _
  rw [he,measureReal_sdiff hi (ball_meas _ _) hf.ne,ball_real _ zero_le_one,one_pow,mul_one]
  exact congrArg (· - π) (loss_rate h hz)

end Round

end RsaFormal.ForceFront.Positive
