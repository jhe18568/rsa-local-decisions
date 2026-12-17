import SoftShelteringPoissonRain.Late.Growth

/-! # Fixed-precision late-time coverage for every bounded pose domain -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Late
open Window Midpoint

open Local SoftSheltering

open RsaFormal.ForceFront.Late.Frame

/-- Fix a single frame for the material before choosing an accuracy,
horizon, pose window, observed material subset or ground set. The number
of rings and time bins use only the shape, tolerances and horizon. There
is no assumption on boundary area for either K or the observation set. -/
theorem uniform_late {K : Set Point} (hK : IsCompact K) (hi : (interior K).Nonempty) :
    ∃ (F : Frame) (hf : F.Fits K),
    let E := shapeE K
    0 < E ∧ ∀ εs εt : ℝ, 0 < εs → 0 < εt →
    ∀ T : ℝ, ∀ hT : 0 < T,
    let r := F.radius E T εs
    let b := F.bins E T εs εt
    let l := dyadic b E⁻¹ T
    0 < b ∧ Mesh T 0 T l ∧ Relative E⁻¹ b l ∧
    (r:ℝ) + 1 ≤ F.radiusFactor εs * horizon E T ∧
    (F.M E T εs:ℝ) ≤ F.sideFactor εs ^ 2 * horizon E T ^ 2 ∧
    (l.length:ℝ) ≤ F.binFactor εs εt * depthFactor * horizon E T ^ 2 ∧
    F.error E T r b ≤ εt + εs ∧
    ∀ Ω : Set Pose, ∀ hΩ : MeasurableSet Ω, ∀ hΩ' : Bornology.IsBounded Ω,
      let S : Scene := ⟨K,hK,hi,Ω,hΩ,hΩ',T,hT⟩
      Ceiling S E ∧
      (∀ z, ((grid S hf).ball (F.roots S z) r).card ≤ F.M E T εs) ∧
      (∀ B : Set Point, MeasurableSet B → B ⊆ K →
        (∀ x, |estimate S hf E r b (F.key x) (atPoint B x) - P S (atPoint B x)| ≤ εt + εs) ∧
        (∀ D : Set Point, MeasurableSet D → 0 < volume.real D →
          |average S hf E r b B D - P S (fraction B D)| ≤ εt + εs)) := by
  obtain ⟨F,hf⟩ := Frame.exists_fit hK hi
  let E := shapeE K
  have hp : 0 < E := (shape_ceiling
    ⟨K,hK,hi,∅,MeasurableSet.empty,Bornology.isBounded_empty,1,zero_lt_one⟩).1
  refine ⟨F,hf,hp,?_⟩
  intro εs εt hs ht T hT
  have hb := F.bins_pos E T εs εt
  have hm := dyadic_mesh (inv_pos.mpr hp) hT hb
  have he := F.error_ok hp.le hT.le hs ht
  refine ⟨hb,hm.2.1,hm.2.2,F.radius_growth _ hp.le hT.le,Frame.cell_growth hf _ hp.le hT.le,
    Frame.grid_growth hf _ hp hT ht,he,?_⟩
  intro Ω hΩ hΩ'
  let S : Scene := ⟨K,hK,hi,Ω,hΩ,hΩ',T,hT⟩
  have hE := shape_ceiling S
  refine ⟨hE,fun z => crop_count (S := S) hf z _,?_⟩
  intro B hB hk
  exact ⟨fun x => (point_bound hf hE _ hb hB hk x).trans he,
    fun _ hD hd => (average_bound hf hE _ hb hB hk hD hd).trans he⟩

end RsaFormal.ForceFront.Late
