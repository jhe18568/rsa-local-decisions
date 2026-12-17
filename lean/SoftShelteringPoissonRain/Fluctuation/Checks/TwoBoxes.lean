import SoftShelteringPoissonRain.Fluctuation.Checks.Naive

/-! # Two compatible outer boxes jointly exclude every centre-cell opportunity -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Grid
namespace Naive

abbrev centreCell := Grid.poses 0 1
abbrev nine := patch 0 1 1
abbrev west := Grid.poses (-3/5,0) (1/10)
abbrev east := Grid.poses (3/5,0) (1/10)
abbrev rest := nine \ (west ∪ east)

variable {p q x : Pose} {S : Scene}

theorem boxes : west ⊆ nine ∧ east ⊆ nine ∧ centreCell ⊆ rest := by
  unfold rest nine west east centreCell patch width
  simp only [Grid.poses,Grid.square,axis,Prod.fst_zero,Prod.snd_zero,Nat.cast_one]
  refine ⟨?_,?_,?_⟩
  · rintro p ⟨hp,⟨a,b⟩,c,d⟩
    exact ⟨hp,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · rintro p ⟨hp,⟨a,b⟩,c,d⟩
    exact ⟨hp,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · rintro p ⟨hp,⟨a,b⟩,c,d⟩
    refine ⟨⟨hp,⟨by linarith,by linarith⟩,by linarith,by linarith⟩,?_⟩
    rintro (⟨_,⟨_,h⟩,_⟩|⟨_,⟨h,_⟩,_⟩) <;> linarith

theorem horizontal (hp : p ∈ west) (hq : q ∈ east) : 1 < euclid p.2 q.2 := by
  have h := sup_le_euclid p.2 q.2
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff] at h
  have ha : p.2.1 < -3/5+1/10/2 := hp.2.1.2
  have hb : 3/5-1/10/2 ≤ q.2.1 := hq.2.1.1
  linarith only [(abs_le.mp h.1).1,ha,hb]

theorem apart : Disjoint west east := by
  refine disjoint_left.mpr fun _ hp hq => ?_
  have h := horizontal hp hq
  norm_num [euclid] at h

theorem short {p q : Point} (h₁ : |p.1-q.1| ≤ 13/20) (h₂ : |p.2-q.2| ≤ 11/20) :
    euclid p q < 1 := by
  rw [← sq_lt_sq₀ (euclid_nn _ _) zero_le_one,euclid_sq]
  linarith only [sq_le_sq.mpr (h₁.trans (le_abs_self _)),sq_le_sq.mpr (h₂.trans (le_abs_self _))]

theorem block (hs : S.K = Disk.K) (hp : p ∈ west) (hq : q ∈ east) (hx : x ∈ centreCell) :
    S.collide x p ∨ S.collide x q := by
  rw [Disk.collision hs,Disk.collision hs]
  simp only [west,east,centreCell,Grid.poses,Grid.square,axis,mem_prod,mem_Ico,
    Prod.fst_zero,Prod.snd_zero] at hp hq hx
  by_cases he : x.2.1 ≤ 0
  · left; apply short <;> rw [abs_le] <;> constructor <;> linarith
  · right; apply short <;> rw [abs_le] <;> constructor <;> linarith

theorem rest_meas : MeasurableSet rest :=
  (patch_meas _ _ _).diff ((Grid.poses_meas _ _).union (Grid.poses_meas _ _))

theorem side_mass (z : Point) :
    poseMeasure.real (poses z (1/10)) = (1/10:ℝ)^2 := by
  have h := cell_mass z 0 (show (0:ℝ) ≤ 1/10 by norm_num)
  rw [cell,centre_zero] at h
  rw [measureReal_def,h,ENNReal.toReal_ofReal (by positivity)]

end Naive

end RsaFormal.ForceFront.Fluctuation
