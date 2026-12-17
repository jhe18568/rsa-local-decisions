import SoftShelteringPoissonRain.Fluctuation.Checks.Material

/-! # Lebesgue-completed observation windows via Borel representatives -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open ProbabilityTheory

variable {W V : Set Point} {C D : Set Pose}

theorem window_congr (S : Scene) (T) (h : W =ᵐ[volume] V) :
    mass S T W = mass S T V ∧ fraction S T W = fraction S T V ∧ alpha W = alpha V := by
  have he : mass S T W = mass S T V :=
    funext fun _ => measureReal_congr (EventuallyEqSet.inter h EventuallyEq.rfl)
  refine ⟨he,by unfold fraction; rw [he,measureReal_congr h],?_⟩
  ext x
  have hp := (measurePreserving_add_right volume x).quasiMeasurePreserving.preimage_ae_eq h
  rw [alpha,alpha,overlap,overlap,measureReal_congr h,
    measureReal_congr (EventuallyEqSet.inter h hp)]

theorem full_area (S : Scene) (T) (hw : NullMeasurableSet W volume) (hp : 0 < volume.real W) :
    (∫ ω, fraction S T W ω ∂storm) = theta S T ∧
    variance (mass S T W) storm = volume.real W * weighted S T (alpha W) ∧
    volume.real W * variance (fraction S T W) storm = weighted S T (alpha W) := by
  have he := hw.toMeasurable_ae_eq
  have hh := (eq72 S T (measurableSet_toMeasurable _ W)
    (hp.trans_eq (measureReal_congr he).symm)).2.2.2
  obtain ⟨hm,hf,ha⟩ := window_congr S T he
  rwa [hm,hf,ha,measureReal_congr he] at hh

theorem full_count (S : Scene) (T) (hc : NullMeasurableSet C poseMeasure) (hb : Bornology.IsBounded C) :
    MemLp (number S C T) 2 storm ∧
      (∫ ω, number S C T ω ∂storm) = poseMeasure.real C * density S T := by
  obtain ⟨D,⟨r,d,h⟩,he,hg⟩ := representative S hc hb
  have hh := (hg T).2
  exact ⟨((Division.build S h.target h.bounded).L2 T).ae_eq hh.symm,by
    rw [integral_congr_ae hh,count_intensity _ h.target h.bounded h.subset,measureReal_congr he]⟩

theorem hit_congr (S : Scene) (T) (h : C =ᵐ[poseMeasure] D) :
    hitEvent S plane C T =ᵐ[storm] hitEvent S plane D T :=
  (unchanged h).mono fun _ he => propext (he S T).1

theorem full_covariance (S : Scene) (T)
    (hc : NullMeasurableSet C poseMeasure) (hb : Bornology.IsBounded C)
    (hd : NullMeasurableSet D poseMeasure) (hb' : Bornology.IsBounded D) :
    covariance (read S plane C T) (read S plane D T) storm =
    emptyProb S plane (C ∪ D) T - emptyProb S plane C T*emptyProb S plane D T := by
  obtain ⟨A,⟨_,_,ha⟩,he,_⟩ := representative S hc hb
  obtain ⟨B,⟨_,_,hg⟩,hf,_⟩ := representative S hd hb'
  have h {C D : Set Pose} (h : C =ᵐ[poseMeasure] D) : read S plane C T =ᵐ[storm] read S plane D T := by
    filter_upwards [hit_congr S T h] with ω hw
    simp only [read,flag,indicator,show ω ∈ hitEvent S plane C T ↔ ω ∈ hitEvent S plane D T from
      iff_of_eq hw]
  rw [cov_ae (h he) (h hf),hit_covariance S plane_meas ha.target hg.target,
    union_formula S plane_meas ha.target hg.target,unchanged_Q S he,unchanged_Q S hf,
    unchanged_Q S (EventuallyEqSet.union he hf)]

end RsaFormal.ForceFront.Fluctuation
