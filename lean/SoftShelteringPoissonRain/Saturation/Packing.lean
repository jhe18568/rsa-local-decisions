import SoftShelteringPoissonRain.Saturation.Joint

/-! # The explicit finite search cap for simultaneous exterior blockers -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

open SoftSheltering Filter
open RsaFormal.ForceFront.Late.Frame
variable {S U : Scene} {F : Late.Frame} {Ω : Set Pose} {t : ℝ}

def roundDisk (z : Point) (r : ℝ) := {p | euclid p z ≤ r}

theorem disk_compact (z : Point) (r : ℝ) : IsCompact (roundDisk z r) :=
  Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_le (euclid_cont z) continuous_const,
    (Metric.isBounded_closedBall (x := z) (r := r)).subset
      fun p hp => Metric.mem_closedBall.mpr ((sup_le_euclid p z).trans hp)⟩

theorem disk_mass (z : Point) {r : ℝ} (hr : 0 ≤ r) :
    volume (roundDisk z r) = ENNReal.ofReal (Real.pi * r^2) := by
  have h := Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  have he : roundDisk z r = Complex.measurableEquivRealProd.symm ⁻¹'
      Metric.closedBall (⟨z.1,z.2⟩ : ℂ) r := rfl
  rw [he,h.measure_preimage measurableSet_closedBall.nullMeasurableSet,Complex.volume_closedBall,
    ENNReal.ofReal_mul Real.pi_pos.le,ENNReal.ofReal_pow hr,mul_comm,
    ← NNReal.coe_real_pi,ENNReal.ofReal_coe_nnreal]

theorem disk_boundary (z : Point) (r : ℝ) : volume {x | euclid x z = r} = 0 := by
  have h := Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  have he : {x | euclid x z = r} = Complex.measurableEquivRealProd.symm ⁻¹'
      Metric.sphere (⟨z.1,z.2⟩ : ℂ) r := rfl
  rw [he,h.measure_preimage Metric.isClosed_sphere.measurableSet.nullMeasurableSet,
    Measure.addHaar_sphere]

theorem disk_int (z : Point) {r : ℝ} (hr : 0 < r) :
    interior (roundDisk z r) = {x | euclid x z < r} := by
  let h := Complex.equivRealProdCLM.toHomeomorph.symm
  have he : roundDisk z r = h ⁻¹' Metric.closedBall (⟨z.1,z.2⟩ : ℂ) r := rfl
  rw [he,← h.preimage_interior,interior_closedBall _ hr.ne']
  rfl

def diameterBound (S : Scene) (d : ℝ) :=
  ∀ x ∈ interior S.K, ∀ y ∈ interior S.K, euclid x y ≤ d

def cap (S : Scene) (d : ℝ) := ⌊4*Real.pi*d^2 / volume.real (interior S.K)⌋₊

theorem single_diameter {d : ℝ} (hd : diameterBound S d) (p : Pose)
    {x y : Point} (hx : x ∈ S.material p) (hy : y ∈ S.material p) : euclid x y ≤ d := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  rw [euclid_rigid]
  exact hd _ hu _ hv

theorem competitor_inside {d : ℝ} (hd : diameterBound S d) {z : Point}
    {p : Pose} (hp : p ∈ (covers S z).H) : S.material p ⊆ roundDisk z (2*d) := by
  obtain ⟨q,hq,hc⟩ := hp.2
  obtain ⟨u,hu,hu'⟩ := not_disjoint_iff.mp hc
  intro x hx
  exact (euclid_tri x u z).trans ((add_le_add (single_diameter hd p hx hu)
    (single_diameter hd q hu' hq.2)).trans_eq (two_mul _).symm)

theorem block_cap {d : ℝ} (hd : diameterBound S d) (z : Point)
    (n : ℕ) (p : Fin n → Pose) (hp : ∀ i, p i ∈ (covers S z).H)
    (hc : Zone.compatiblePoses S p) : n ≤ cap S d := by
  obtain ⟨x,hx⟩ := S.solid
  have hd' := (euclid_nn x x).trans (hd x hx x hx)
  have hpos : 0 < volume.real (interior S.K) :=
    ENNReal.toReal_pos ((isOpen_interior.measure_pos volume S.solid).ne') (interior_finite S)
  have hm (i) : volume (S.material (p i)) = volume (interior S.K) :=
    (poseMotion (p i)).volume_image _
  have hu : volume.real (⋃ i, S.material (p i)) = n * volume.real (interior S.K) := by
    rw [measureReal_iUnion_fintype (f := fun i => S.material (p i))
      (fun i j h => by_contra (hc i j h))
      (fun i => by rw [S.material_eq]; exact isOpen_interior.measurableSet)
      (fun i => (hm i).trans_ne (interior_finite S))]
    simp [measureReal_def,hm]
  apply Nat.le_floor
  rw [le_div_iff₀ hpos,← hu]
  refine (measureReal_mono (iUnion_subset fun i => competitor_inside hd (hp i))
    (disk_compact z (2*d)).measure_lt_top.ne).trans_eq ?_
  rw [measureReal_def,disk_mass _ (by positivity),ENNReal.toReal_ofReal (by positivity)]
  ring

theorem capped_threat {d : ℝ} (hd : diameterBound S d) (z : Point) (Y : State) :
    (covers S z).threat Y ↔ ∃ n, 1 ≤ n ∧ n ≤ cap S d ∧ 0 < (covers S z).J Y n := by
  constructor
  · rintro ⟨n,hn,h⟩
    exact ⟨n,hn,le_of_not_gt fun he =>
      h.ne' ((covers S z).witness_cap (block_cap hd z) he),h⟩
  · rintro ⟨n,hn,_,h⟩
    exact ⟨n,hn,h⟩

end RsaFormal.ForceFront.Saturation
