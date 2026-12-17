import SoftShelteringPoissonRain.Fluctuation.Intensity.Rigid

/-! # A clique first-hit term is exactly the void price of its exclusion domain -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

def Clique (S : Scene) (C : Set Pose) := ∀ p ∈ C, ∀ q ∈ C, S.collide p q

variable {S : Scene} {C D : Set Pose} {T : ℝ≥0∞} {p : Pose} {t : ℝ}

theorem Clique.sub (h : Clique S C) (hs : D ⊆ C) : Clique S D :=
  fun _ hp _ hq => h _ (hs hp) _ (hs hq)

theorem ground_clique (S : Scene) (x : Point) : Clique S (ground S plane x) :=
  fun _ hp _ hq => not_disjoint_iff.mpr ⟨x,hp.2,hq.2⟩

theorem turn_ae : ∀ᵐ p ∂poseMeasure, p ∈ plane := by
  have he : (plane : Set Pose)ᶜ = (Icc (0:ℝ) (2*Real.pi))ᶜ ×ˢ (univ : Set Point) := by
    ext; simp [plane]
  rw [ae_iff]
  change poseMeasure planeᶜ = 0
  rw [he,poseMeasure,Measure.prod_prod,measure_compl measurableSet_Icc (measure_ne_top _ _),
    measure_univ,Disk.angle_mass,tsub_self,zero_mul]

theorem restrict_plane (C : Set Pose) : poseMeasure (plane ∩ C) = poseMeasure C :=
  measure_congr (turn_ae.mono fun _ h => propext (and_iff_right h))

theorem ground_mass (S : Scene) (x) : poseMeasure (ground S plane x) = volume (interior S.K) :=
  (restrict_plane _).trans (fiber_mass isOpen_interior.measurableSet _)

theorem exclusion_mass (S : Scene) (p) : poseMeasure.real (exclusion S p) = shapeE S.K := by
  rw [measureReal_def,exclusion,restrict_plane,ban_mass,ENNReal.toReal_ofReal (shape_ceiling S).1.le]

theorem setup_of_bounded (S : Scene) (hc : MeasurableSet C) (hb : Bornology.IsBounded C)
    (hs : C ⊆ plane) : ∃ r d, Setup S plane C 0 r d := by
  obtain ⟨r,hr,he⟩ := exists_radius S
  have hh := hb.isCompact_closure
  obtain ⟨a,ha⟩ := hh.bddAbove_image (((euclid_cont 0).comp continuous_snd).continuousOn)
  exact ⟨max a 0,2*r,plane_meas,plane_turns,hc,hs,
    fun p hp => (ha ⟨p,subset_closure hp,rfl⟩).trans (le_max_left _ _),diameter he,
    le_max_right _ _,by positivity⟩

def acceptance (S : Scene) (s : ℝ) :=
  storm (hitEvent S plane (exclusion S 0) (ENNReal.ofReal s))ᶜ

def densityMass (S : Scene) (T) := ∫⁻ s in limitTimes T, acceptance S s

def density (S : Scene) (T) := (densityMass S T).toReal

theorem Clique.union_eq (hc : Clique S C) (hs : C ⊆ plane) (hp : p ∈ C) :
    C ∪ (plane ∩ ban S p) = exclusion S p :=
  union_eq_self_of_subset_left fun _ h => ⟨hs h,hc _ h _ hp⟩

theorem Clique.first_hit (hc : Clique S C) (hs : C ⊆ plane) (hp : p ∈ C) (ht : 0 < t)
    (T z r d) : (afterFirst S plane C T z r d (p,t)).H S = acceptance S t := by
  rw [acceptance,← exclusion_prob S p,← miss_price S (show exclusion S p ⊆ plane
    from inter_subset_left) _ z r d]
  let U := afterFirst S plane C T z r d (p,t)
  let V := miss plane (exclusion S p) (ENNReal.ofReal t) z r d
  have hA : U.A = V.A := by
    rw [show U.A = _ from first_test S plane C T z r d (p,t),hc.union_eq hs hp]
    simp only [V,miss,active_finite ht]
  have hD : U.D = V.D := by
    rw [show U.D = _ from first_free S plane C T z r d (p,t),hc.union_eq hs hp]
    rfl
  apply congrArg storm
  ext ω
  have he : U.kept S (raw ω) = V.kept S (raw ω) := by rw [Task.kept,Task.kept,hD]
  change U.pass S (raw ω) ↔ V.pass S (raw ω)
  rw [Task.pass,Task.pass,Task.enough,Task.enough,he,hA]
  exact and_congr (iff_of_true (.inl trivial) (.inl trivial)) Iff.rfl

end RsaFormal.ForceFront.Fluctuation
