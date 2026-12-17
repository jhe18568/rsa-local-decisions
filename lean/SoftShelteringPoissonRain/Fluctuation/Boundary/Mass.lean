import SoftShelteringPoissonRain.Fluctuation.Boundary.Fubini

/-! # Exact total mass carried by a bounded centre window, with no discarded edge tiles -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Edge

def body (S : Scene) (C : Set Pose) (T : ℝ≥0∞) (ω : Sample) :=
  ⋃ p ∈ occupants S C T (raw ω), S.material p.1

variable {S : Scene} {C : Set Pose} {T : ℝ≥0∞} {W : Set Point}
  {ω : Sample} {x : Point}

theorem body_mem : x ∈ body S C T ω ↔ ω ∈ event S T C x := by
  rw [body,mem_iUnion₂]
  exact ⟨fun ⟨p,hp,h⟩ => ⟨p,hp.1,⟨hp.2.1,h⟩,hp.2.2⟩,
    fun ⟨p,hp,hc,he⟩ => ⟨p,⟨hp,hc.1,he⟩,hc.2⟩⟩

theorem body_meas (S : Scene) (C T ω) : MeasurableSet (body S C T ω) := by
  apply IsOpen.measurableSet
  exact isOpen_biUnion fun p _ => by rw [Scene.material_eq]; exact isOpen_interior

theorem body_area (S : Scene) (hc : MeasurableSet C) (hb : Bornology.IsBounded C)
    (hw : RegularRain S univ (raw ω)) (T) :
    volume.real (body S C T ω) = area S * number S C T ω := by
  have hf := (Division.build S hc hb).finite hw T
  have hm (p : Atom) : volume (S.material p.1) = volume (interior S.K) :=
    (poseMotion p.1).volume_image _
  have hh := hw.sub (Y := raw ω ∩ space plane) inter_subset_left
  have he : body S C T ω = ⋃ p ∈ hf.toFinset, S.material p.1 := by
    simp only [hf.mem_toFinset,body]
  rw [he,measureReal_biUnion_finset (f := fun p : Atom => S.material p.1)
    (fun i hi j hj hn => by_contra (winners_compatible hh.1 hh.2.1
      (hf.mem_toFinset.mp hi).1 (hf.mem_toFinset.mp hj).1 hn))
    (fun p _ => by rw [Scene.material_eq]; exact isOpen_interior.measurableSet)
    (fun p _ => (hm p).trans_ne (interior_finite S))]
  simp [measureReal_def,hm,area,number,Measure.count_apply_finite _ hf,mul_comm]

theorem whole (S : Scene) (hc : MeasurableSet C) (hb : Bornology.IsBounded C)
    (hh : ∀ p ∈ C, S.material p ⊆ W) (T) :
    readout S T C W =ᵐ[storm] fun ω => area S * number S C T ω := by
  filter_upwards [regular S MeasurableSet.univ] with ω hw
  have he : field S T C ω = (body S C T ω).indicator (1 : Point → ℝ) := by
    ext; simp only [field,flag,indicator,body_mem,Pi.one_apply]
  have hs : body S C T ω ⊆ W := iUnion₂_subset fun p hp => hh p.1 hp.2.1
  rw [readout,he,integral_indicator_one (body_meas S C T ω),measureReal_restrict_apply
    (body_meas S C T ω),inter_eq_self_of_subset_left hs,body_area S hc hb hw]

end Edge

end RsaFormal.ForceFront.Fluctuation
