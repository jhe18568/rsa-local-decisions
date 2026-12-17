import SoftShelteringPoissonRain.Positive.Stop
import SoftShelteringPoissonRain.Saturation.Main

/-! # From the two positive branches to the actual mean covered area on the plane -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

open Late.Frame

/-- A ball about the declared body origin. No assumption on its being
an interior point is used. -/
def enclosing (S : Scene) (R : ℝ) := ∀ x ∈ interior S.K, euclid x 0 ≤ R

variable {S : Scene} {R t : ℝ} {F : Frame} {Ω : Set Pose}

theorem exists_radius (S : Scene) : ∃ R > 0, enclosing S R := by
  obtain ⟨x,hx⟩ := S.solid
  obtain ⟨y,_,hy⟩ := S.compact.exists_isMaxOn ⟨x,interior_subset hx⟩ (euclid_cont 0).continuousOn
  exact ⟨euclid y 0 + 1,by linarith [euclid_nn y 0],
    fun _ h => (hy (interior_subset h)).trans (le_add_of_nonneg_right zero_le_one)⟩

theorem reaches (hr : enclosing S R) {p : Pose} {z : Point} (hz : z ∈ S.material p) :
    euclid p.2 z ≤ R := by
  have he : (poseMotion p).apply 0 = p.2 := by simp [poseMotion,RigidMotion2D.apply]
  obtain ⟨x,hx,rfl⟩ := hz
  rw [euclid_sym,← he,euclid_rigid]
  exact hr x hx

theorem diameter (hr : enclosing S R) : reachBound S (2*R) := by
  intro p q h
  obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp h
  refine (euclid_tri _ z _).trans ?_
  rw [two_mul,euclid_sym z]
  exact add_le_add (reaches hr hz) (reaches hr hz')

def ground (S : Scene) (Ω : Set Pose) (z : Point) := Ω ∩ fiber (interior S.K) z

theorem ground_meas (S : Scene) (ho : MeasurableSet Ω) (z : Point) :
    MeasurableSet (ground S Ω z) := ho.inter (fiber_meas isOpen_interior.measurableSet z)

theorem ground_setup (hr : enclosing S R) (ho : MeasurableSet Ω) (hb : Turns Ω)
    (z : Point) : Setup S Ω (ground S Ω z) z R (2*R) := by
  obtain ⟨x,hx⟩ := S.solid
  have hn := (euclid_nn _ _).trans (hr x hx)
  exact ⟨ho,hb,ground_meas _ ho _,inter_subset_left,fun _ hp => reaches hr hp.2,
    diameter hr,hn,by positivity⟩

def panel (hr : enclosing S R) (z : Point) : Panel :=
  ⟨S,plane,ground S plane z,z,R,2*R,ground_setup hr plane_meas plane_turns z⟩

theorem ground_terminal (S : Scene) (ho : MeasurableSet Ω) (z : Point) :
    hitProb S Ω (ground S Ω z) ⊤ = pointProbability S (law Ω) z := by
  rw [hit_probability S ho (ground_meas _ ho _),active_all]
  simp only [inter_univ]
  exact measureReal_congr ((raw_inside ho).mono fun _ h => propext
    (point_on (S := S) (U := S) (C := ground S Ω z) rfl rfl h))

theorem ground_current (S : Scene) (ho : MeasurableSet Ω) (z : Point) (ht : 0 < t) :
    hitProb S Ω (ground S Ω z) (ENNReal.ofReal t) = pointProbability S (old Ω t) z := by
  rw [current_eq S ho (ground_meas _ ho _) ht]
  exact measureReal_congr ((old_regular S ho t).mono fun _ h => propext
    (point_on (S := S) (U := S) (C := ground S Ω z) rfl rfl h.2.2))

theorem ground_bracket (hr : enclosing S R) (z : Point) {W : Set Point} (hw : 0 < volume.real W) :
    let C := ground S plane z
    (∀ n, areaMean S (law plane) W ∈ Icc (plus S plane C ⊤ z R (2*R) n)
      (1 - minus S plane C ⊤ z R (2*R) n)) ∧
    Antitone (gap S plane C ⊤ z R (2*R)) ∧
      Tendsto (gap S plane C ⊤ z R (2*R)) atTop (nhds 0) := by
  rw [stationary_area S z _ hw (stationary_terminal S),← ground_terminal S plane_meas]
  exact bracket (ground_setup hr plane_meas plane_turns z) ⊤

/-- A fixed prefix time works. Later iterations change only the degree,
spatial crop, time mesh and accuracy of the supplied lower sums. -/
theorem ground_stop (hr : enclosing S R) (hf : F.Fits S.K) (z : Point)
    {ε : ℝ} (ht : 0 < t) (he : 0 < ε) :
    let P := panel hr z
    let q := fun n => P.plan n hf ht ε
    ∀ p : ℕ → Report, (∀ n, (p n).accurate (P.values n (q n)) ε) →
    ∃ n, (q n).accept (p n) ε ∧ (∀ j < n, ¬ (q j).accept (p j) ε) ∧
      ∀ W : Set Point, 0 < volume.real W →
        (p n).containsBoth (q n).spatialError (areaMean S (law plane) W)
          (areaMean S (law plane) W - areaMean S (old plane t) W) := by
  intro P q p hp
  obtain ⟨k,hk,hm,h⟩ := P.first_stop hf ht he p hp
  refine ⟨k,hk,hm,?_⟩
  intro W hw
  rw [stationary_area S z _ hw (stationary_terminal S),
    stationary_area S z _ hw (fun w => stationary_prefix S w ht),
    ← ground_terminal S plane_meas,← ground_current S plane_meas z ht]
  exact h

end RsaFormal.ForceFront.Positive
