import SoftShelteringPoissonRain.Fluctuation.Intensity.SmallCell

/-! # The actual union of accepted interiors and its random area -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

def film (S : Scene) (T : ℝ≥0∞) (ω : Sample) :=
  ⋃ p ∈ occupants S plane T (raw ω), S.material p.1

def mass (S : Scene) (T : ℝ≥0∞) (W : Set Point) (ω : Sample) :=
  volume.real (W ∩ film S T ω)

def fraction (S : Scene) (T : ℝ≥0∞) (W : Set Point) (ω : Sample) :=
  mass S T W ω / volume.real W

variable {S : Scene} {T : ℝ≥0∞} {W : Set Point} {ω : Sample} {x : Point}

theorem film_mem : x ∈ film S T ω ↔ ω ∈ cover S T x := by
  rw [film,mem_iUnion₂]
  exact ⟨fun ⟨p,hp,h⟩ => ⟨p,hp.1,⟨hp.2.1,h⟩,hp.2.2⟩,
    fun ⟨p,hp,hc,he⟩ => ⟨p,⟨hp,hc.1,he⟩,hc.2⟩⟩

theorem actual_film (S : Scene) :
    ∀ᵐ ω ∂storm, ∀ T, film S T ω = materialUnion S (raw ω ∩ active T) := by
  filter_upwards [regular S MeasurableSet.univ,plane_support] with ω hx hs T
  ext x
  rw [film_mem,cover,hitEvent,mem_ofPred_eq,hit_on_cut hx.1,inter_eq_self_of_subset_left hs]
  exact ⟨fun ⟨p,hp,h⟩ => ⟨p,hp,h.2⟩,fun ⟨p,hp,h⟩ => ⟨p,hp,hs hp.1.1,h⟩⟩

theorem film_joint (S : Scene) (T) :
    MeasurableSet {z : Sample × Point | z.2 ∈ film S T z.1} := by
  simp only [film_mem]
  exact (cover_joint S T).preimage measurable_swap

theorem film_meas (S : Scene) (T ω) : MeasurableSet (film S T ω) :=
  (film_joint S T).preimage (f := fun x : Point => (ω,x)) measurable_prodMk_left

theorem mass_meas (S : Scene) (T) (hw : MeasurableSet W) : Measurable (mass S T W) :=
  (measurable_measure_prodMk_left (ν := volume)
    ((hw.preimage measurable_snd).inter (film_joint S T))).ennreal_toReal

theorem mass_L2 (S : Scene) (T) (hw : MeasurableSet W) (hf : volume W ≠ ∞) :
    MemLp (mass S T W) 2 storm := by
  apply MemLp.of_bound (mass_meas S T hw).aestronglyMeasurable (volume.real W)
  exact Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs,mass,abs_of_nonneg measureReal_nonneg]
    exact measureReal_mono inter_subset_left hf

theorem mass_integral (S : Scene) (T W ω) :
    mass S T W ω = ∫ x in W, flag (cover S T x) ω := by
  have he : (fun x => flag (cover S T x) ω) = (film S T ω).indicator (1 : Point → ℝ) := by
    ext; simp only [flag,indicator,film_mem,Pi.one_apply]
  rw [he,integral_indicator_one (film_meas S T ω),measureReal_restrict_apply (film_meas S T ω),
    inter_comm]
  rfl

theorem mass_mean (S : Scene) (T) (hf : volume W ≠ ∞) :
    (∫ ω, mass S T W ω ∂storm) = volume.real W * theta S T := by
  have : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.mpr hf
  have hi : Integrable (Function.uncurry fun ω x => flag (cover S T x) ω)
      (storm.prod (volume.restrict W)) := by
    have hm := (cover_joint S T).preimage measurable_swap
    exact (integrable_const (1:ℝ)).indicator hm
  simp_rw [mass_integral]
  rw [integral_integral_swap hi]
  simp only [flag_mean (cover_meas S T _),cover_probability,setIntegral_const,smul_eq_mul]

theorem fraction_mean (S : Scene) (T) (hw : 0 < volume.real W) :
    (∫ ω, fraction S T W ω ∂storm) = theta S T := by
  simp only [fraction,integral_div,mass_mean S T (finite_ground hw),mul_div_cancel_left₀ _ hw.ne']

end RsaFormal.ForceFront.Fluctuation
