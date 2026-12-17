import SoftShelteringPoissonRain.Local.Mean

/-! # Uniform point and ground-window coverage bounds, and boundary conventions -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Local
open Window

variable {S : Scene}

open Midpoint SoftSheltering

variable {K H D : Set Point} {h E : ℝ} {l : Cells}

theorem point_event (S : Scene) (hH : MeasurableSet H) (z : Point) :
    P S (atPoint H z) = (process S.window.spacetime).real (S.hitEvent (fiber H z)) := by
  have he : (fun a => atPoint H z (out (S.rsa a))) = (S.hitEvent (fiber H z)).indicator 1 := by
    funext a
    have hi : z ∈ covered H (out (S.rsa a)) ↔ a ∈ S.hitEvent (fiber H z) := by
      simp [covered,out_mem,Scene.hitEvent,fiber]
    simp [atPoint,indicator,hi]
  rw [P,he,integral_indicator_one (MeasurableSet.compl_iff.mp
    (S.miss_event (fiber_meas hH z)))]

theorem point_Q (S : Scene) (l : Cells) (H : Set Point) (z : Point) :
    Qf S l (atPoint H z) = Q S.window l {a | ∃ i, a.2 i ∈ fiber H z} := by
  let B := {Y | z ∈ covered H Y}
  have he : atPoint H z = B.indicator 1 := by
    funext Y
    simp [atPoint,indicator,B]
  have he' : cfg ⁻¹' B = {a | ∃ i, a.2 i ∈ fiber H z} := by
    ext a
    change z ∈ covered H (cfg a) ↔ ∃ i, a.2 i ∈ fiber H z
    constructor
    · intro hz
      obtain ⟨p,hp,hm⟩ := mem_iUnion₂.mp hz
      obtain ⟨i,rfl⟩ := (cfg_mem _ _).mp hp
      exact ⟨i,hm⟩
    · rintro ⟨i,hi⟩
      exact mem_iUnion₂.mpr ⟨a.2 i,(cfg_mem _ _).mpr ⟨i,rfl⟩,hi⟩
  rw [he,Qf_indicator,he']

theorem avoid_boundary (S : Scene) (hn : volume (frontier S.K) = 0) (z : Point) :
    ∀ᵐ p ∂S.window.μ, p ∉ fiber (frontier S.K) z := by
  apply ae_restrict_of_ae
  rw [ae_iff]
  simp only [not_not]
  exact (fiber_mass isClosed_frontier.measurableSet z).trans hn

theorem point_eq_inside (S : Scene) (z : Point) (Y : State)
    (ha : ∀ p ∈ Y, p ∉ fiber (frontier S.K) z) :
    atPoint S.K z Y = atPoint (interior S.K) z Y := by
  have he : z ∈ covered S.K Y ↔ z ∈ covered (interior S.K) Y := by
    simp only [covered,mem_iUnion]
    refine exists_congr fun p => exists_congr fun hp => ?_
    have h := ha p hp
    change z ∉ (poseMotion p).apply '' frontier S.K at h
    rw [frontier,S.compact.isClosed.closure_eq,image_sdiff (poseMotion p).injective] at h
    exact ⟨fun hz => by_contra fun h' => h ⟨hz,h'⟩, fun h => image_mono interior_subset h⟩
  simp [atPoint,indicator,he]

theorem no_boundary_marks (S : Scene) (hn : volume (frontier S.K) = 0) (z : Point)
    (η : Measure ℝ) [IsFiniteMeasure η] :
    ∀ᵐ a ∂process (S.window.μ.prod η),
      inside (Prod.fst ⁻¹' (fiber (frontier S.K) z)ᶜ) a := by
  apply process_inside _ ((fiber_meas isClosed_frontier.measurableSet z).compl.preimage measurable_fst)
  exact Measure.quasiMeasurePreserving_fst.ae (avoid_boundary S hn z)

/-- Fixed z, almost surely no boundary contact in either position law.
The time measure in the second equality may be atomic. -/
theorem boundary_convention (S : Scene) (hn : volume (frontier S.K) = 0) (z : Point) (l : Cells) :
    P S (atPoint S.K z) = P S (atPoint (interior S.K) z) ∧
    approx S l (atPoint S.K z) = approx S l (atPoint (interior S.K) z) := by
  constructor
  · apply integral_congr_ae
    filter_upwards [no_boundary_marks S hn z S.window.time] with a ha
    apply point_eq_inside S z
    intro p hp
    obtain ⟨i,rfl⟩ := (out_mem _ _).mp hp
    exact accepted_inside S.window.C ha univ i
  · apply congrArg (· / Z S.window l)
    apply integral_congr_ae
    rw [tables_eq]
    apply Measure.ae_smul_measure
    filter_upwards [no_boundary_marks S hn z (nodes l)] with a ha
    congr 1
    apply point_eq_inside S z
    intro p hp
    obtain ⟨i,rfl⟩ := (out_mem _ _).mp hp
    exact ha i

/-- Spatial integration also identifies the two conventions, on every
finite table, without any probability argument. -/
theorem fraction_inside (S : Scene) (hn : volume (frontier S.K) = 0) (D : Set Point) (Y : State) :
    fraction S.K D Y = fraction (interior S.K) D Y := by
  have h : ∀ᵐ z : Point, ∀ p ∈ Y, p ∉ fiber (frontier S.K) z := by
    apply (Y.eventually_all).mpr
    intro p _
    rw [ae_iff]
    simp only [not_not]
    exact ((poseMotion p).volume_image (frontier S.K)).trans hn
  rw [fraction_integral S.compact.measurableSet,
    fraction_integral (show MeasurableSet (interior S.K) from isOpen_interior.measurableSet)]
  congr 1
  exact integral_congr_ae (ae_restrict_of_ae (h.mono fun z hz => point_eq_inside S z Y hz))

theorem interior_finite (S : Scene) : volume (interior S.K) ≠ ⊤ :=
  ((measure_mono interior_subset).trans_lt S.compact.measure_lt_top).ne

/-- The two standard coverage observables share the same absolute error
bound. No uniformity in time, only in the finite pose domain, is asserted. -/
theorem coverage_bounds (hl : Mesh h 0 S.T l) (hE : Ceiling S E)
    (hk : E*h ≤ 1/4) (hs : 5*(E*h)*(Real.exp (E*S.T)-1) < 1)
    (hh : MeasurableSet H) (hsub : H ⊆ S.K) :
    (∀ z, |approx S l (atPoint H z) - P S (atPoint H z)| ≤
      allowance E h S.T (volume.real S.K)) ∧
    (∀ D, 0 < volume.real D → |approx S l (fraction H D) - P S (fraction H D)| ≤
      allowance E h S.T (volume.real S.K)) := by
  have hf : volume H ≠ ⊤ := ((measure_mono hsub).trans_lt S.compact.measure_lt_top).ne
  have he := allowance_mono (h := h) hE.1 S.pos.le
    (measureReal_mono (μ := volume) hsub S.compact.measure_lt_top.ne)
  exact ⟨fun z => (point_cover hl hE hk hs hh hf z).trans he,
    fun D hd => (mean_cover hl hE hk hs hh hf hd).trans he⟩

/-- Same K, T, grid and E for *all* bounded Borel pose domains Ω,
all ground points z and all positive finite area observation windows D.
The explicit E is the full-angle exclusion mass of the open interior. -/
theorem area_independent (hK : IsCompact K) (hi : (interior K).Nonempty)
    {T : ℝ} (ht : 0 < T) (hl : Mesh h 0 T l)
    (hk : shapeE K * h ≤ 1/4) (hs : 5*(shapeE K*h)*(Real.exp (shapeE K*T)-1) < 1) :
    ∀ (Ω : Set Pose) (hm : MeasurableSet Ω) (hb : Bornology.IsBounded Ω),
      let S : Scene := ⟨K,hK,hi,Ω,hm,hb,T,ht⟩
      let bound := volume.real K / shapeE K * (3/2) * (shapeE K*h)^2 * (Real.exp (2*shapeE K*T)-1)
      ∀ H : Set Point, MeasurableSet H → H ⊆ K →
        (∀ z, |approx S l (atPoint H z) - P S (atPoint H z)| ≤ bound) ∧
        (∀ D, 0 < volume.real D → |approx S l (fraction H D) - P S (fraction H D)| ≤ bound) := by
  intro Ω hm hb S bound H hH hsub
  exact coverage_bounds (S := S) hl (shape_ceiling S) hk hs hH hsub

end RsaFormal.ForceFront.Local
