import SoftShelteringPoissonRain.Fluctuation.Lattice.Geometry

/-! # The nine-cell packing bound uses actual interior area and all orientations -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

def area (S : Scene) := volume.real (interior S.K)

theorem area_pos (S : Scene) : 0 < area S :=
  ENNReal.toReal_pos (isOpen_interior.measure_pos volume S.solid).ne' (interior_finite S)

namespace Grid

def capacity (S : Scene) (d : ℝ) := ⌈16*d^2 / area S⌉₊

variable {S : Scene} {d : ℝ}

theorem axis_span {x p z : ℝ} (hx : |x-p| < d/2) (hp : p ∈ axis z (width d 1)) :
    x ∈ axis z (4*d) := by
  simp only [axis,width,Nat.cast_one,mem_Ico] at hp ⊢
  rw [abs_lt] at hx
  constructor <;> linarith

theorem enclosed (hd : 0 < d) (hr : enclosing S (d/2)) {z : Point} {p}
    (hp : p ∈ patch z d 1) : S.material p ⊆ square z (4*d) := by
  intro x hx
  have h := material_strict hd hr hx
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq] at h
  exact ⟨axis_span h.1 hp.2.1,axis_span h.2 hp.2.2⟩

theorem packing (hd : 0 < d) (hr : enclosing S (d/2)) (z : Point) :
    Test.capacity S (patch z d 1) (capacity S d) := by
  intro Y hf hy hc
  let f := fun p : Atom => S.material p.1
  have hu : (⋃ p ∈ hf.toFinset, f p) ⊆ square z (4*d) :=
    iUnion₂_subset fun _ hp => enclosed hd hr (hy (hf.mem_toFinset.mp hp))
  have hm (p : Atom) : volume (f p) = volume (interior S.K) := (poseMotion p.1).volume_image _
  have he : volume.real (⋃ p ∈ hf.toFinset, f p) = Y.ncard * area S := by
    rw [measureReal_biUnion_finset (f := f)
      (fun i hi j hj h => by_contra (hc i (hf.mem_toFinset.mp hi) j (hf.mem_toFinset.mp hj) h))
      (fun p _ => by unfold f; rw [Scene.material_eq]; exact isOpen_interior.measurableSet)
      (fun p _ => (hm p).trans_ne (interior_finite S))]
    simp [area,measureReal_def,hm,ncard_eq_toFinset_card _ hf]
  apply (Nat.cast_le (α := ℝ)).mp
  refine le_trans ?_ (Nat.le_ceil (16*d^2/area S))
  rw [le_div_iff₀ (area_pos S),← he]
  have h := square_mass z (show 0 ≤ 4*d by positivity)
  refine (measureReal_mono hu (h.trans_ne ENNReal.ofReal_ne_top)).trans_eq ?_
  rw [measureReal_def,h,ENNReal.toReal_ofReal (by positivity)]
  ring

def risk (S : Scene) (d t : ℝ) := Test.chance S (patch 0 d 1) (poses 0 d) t

def budget (S : Scene) (d t : ℝ) :=
  Test.sumBound S (patch 0 d 1) (poses 0 d) (capacity S d) t

theorem risk_le (hd : 0 < d) (hr : enclosing S (d/2)) {t : ℝ} (ht : 0 ≤ t) :
    risk S d t ≤ budget S d t :=
  Test.chance_le (patch_meas _ _ _) (poses_bounded _ _) (poses_meas _ _) (poses_bounded _ _)
    (packing hd hr _) ht

theorem budget_limit (S : Scene) (d) : Tendsto (budget S d) atTop (nhds 0) :=
  Test.decay_sum _ (poses_bounded _ _) (poses_meas _ _) _

theorem risk_limit (hd : 0 < d) (hr : enclosing S (d/2)) :
    Tendsto (risk S d) atTop (nhds 0) :=
  Test.chance_limit (patch_meas _ _ _) (poses_bounded _ _) (poses_meas _ _) (poses_bounded _ _)
    (packing hd hr _)

theorem risk_eq (S : Scene) (d t) (z : Point) :
    Test.chance S (patch z d 1) (poses z d) t = risk S d t :=
  le_antisymm
    (Test.relocate S (patch_meas _ _ _) (poses_meas _ _) (shift_poses z _ _) (shift_poses z _ _) t)
    (Test.relocate S (patch_meas _ _ _) (poses_meas _ _) (shift_poses 0 _ _) (shift_poses 0 _ _) t)

end Grid

end RsaFormal.ForceFront.Fluctuation
