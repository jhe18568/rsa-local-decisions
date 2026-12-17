import SoftShelteringPoissonRain.Fluctuation.Checks.Null

/-! # Changing the coverage convention when the particle boundary is null -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

variable {S : Scene} {z : Point}

/-- The only extra geometry needed to identify coverage by the closed
material with coverage by its interior in these readouts. -/
def nullEdge (S : Scene) := volume (S.K \ interior S.K) = 0

def solidFilm (S : Scene) (T : ℝ≥0∞) (ω : Sample) :=
  ⋃ p ∈ occupants S plane T (raw ω), (poseMotion p.1).apply '' S.K

theorem edge_ae (h : nullEdge S) : S.K =ᵐ[volume] interior S.K := by
  rw [ae_eq_set]
  exact ⟨h,by rw [sdiff_eq_empty.mpr interior_subset,measure_empty]⟩

theorem material_area (h : nullEdge S) : area S = volume.real S.K :=
  (measureReal_congr (edge_ae h)).symm

theorem cover_convention (h : nullEdge S) (z : Point) :
    (plane ∩ fiber S.K z) =ᵐ[poseMeasure] ground S plane z := by
  have he : (fiber S.K z \ fiber (interior S.K) z) = fiber (S.K \ interior S.K) z := by
    ext p; simp only [Set.mem_sdiff,in_fiber]
  have hf : fiber S.K z =ᵐ[poseMeasure] fiber (interior S.K) z := by
    rw [ae_eq_set,he,fiber_mass (S.compact.measurableSet.diff isOpen_interior.measurableSet)]
    refine ⟨h,?_⟩
    rw [sdiff_eq_empty.mpr (show fiber (interior S.K) z ⊆ fiber S.K z from
      fun p hp => image_mono (f := (poseMotion p).apply) interior_subset hp),measure_empty]
  exact EventuallyEqSet.inter (EventuallyEq.rfl) hf

theorem fixed_ground (h : nullEdge S) (z : Point) :
    ∀ᵐ ω ∂storm, ∀ T, z ∈ solidFilm S T ω ↔ ω ∈ cover S T z := by
  filter_upwards [unchanged (cover_convention h z)] with ω hw T
  refine Iff.trans ?_ (hw S T).1
  rw [solidFilm,mem_iUnion₂]
  exact ⟨fun ⟨p,hp,h⟩ => ⟨p,hp.1,⟨hp.2.1,h⟩,hp.2.2⟩,
    fun ⟨p,hp,hc,he⟩ => ⟨p,⟨hp,hc.1,he⟩,hc.2⟩⟩

/-- The exceptional spatial set is allowed to depend on the sample. -/
theorem film_convention (h : nullEdge S) (T ω) : solidFilm S T ω =ᵐ[volume] film S T ω := by
  have hc : (occupants S plane T (raw ω)).Countable :=
    (raw_countable ω).mono fun _ h => h.1.1.1
  have hs : film S T ω ⊆ solidFilm S T ω := by
    rintro x hx
    obtain ⟨p,hp,he⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨p,hp,image_mono interior_subset he⟩
  rw [ae_eq_set,sdiff_eq_empty.mpr hs,measure_empty]
  refine ⟨?_,rfl⟩
  have he : volume (⋃ p ∈ occupants S plane T (raw ω),
      (poseMotion p.1).apply '' (S.K \ interior S.K)) = 0 :=
    (measure_biUnion_null_iff hc).mpr fun i _ => ((poseMotion i.1).volume_image _).trans h
  refine measure_mono_null ?_ he
  intro x hx
  obtain ⟨p,hp,y,hy,rfl⟩ := mem_iUnion₂.mp hx.1
  exact mem_iUnion₂.mpr ⟨p,hp,y,⟨hy,fun h =>
    hx.2 (mem_iUnion₂.mpr ⟨p,hp,y,h,rfl⟩)⟩,rfl⟩

theorem union_area (h : nullEdge S) (T ω W) :
    volume.real (W ∩ solidFilm S T ω) = mass S T W ω :=
  measureReal_congr (EventuallyEqSet.inter EventuallyEq.rfl (film_convention h T ω))

end RsaFormal.ForceFront.Fluctuation
