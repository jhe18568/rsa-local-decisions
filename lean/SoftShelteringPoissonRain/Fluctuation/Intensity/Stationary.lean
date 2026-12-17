import SoftShelteringPoissonRain.Fluctuation.Tails.Exchange

/-! # Invariance of actual infinite-rain hit probabilities under pose changes -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

variable {S : Scene} {C D C' D' : Set Pose} {g : Pose → Pose}

/-- The map need only preserve the pose law and edges. This includes
angle charts which identify the endpoints of a full turn. -/
theorem invariant_hit (hg : MeasurePreserving g poseMeasure poseMeasure)
    (hp : ∀ p ∈ plane, g p ∈ plane)
    (he : ∀ p q, S.collide (g p) (g q) ↔ S.collide p q)
    (hc : MeasurableSet C') (hC : ∀ p ∈ plane, g p ∈ C' ↔ p ∈ C) (T) :
    storm (hitEvent S plane C T) = storm (hitEvent S plane C' T) := by
  let f := Prod.map g (id : ℝ → ℝ)
  have hf : MeasurePreserving f base base := by
    rw [split_base]; exact hg.prod (MeasurePreserving.id times)
  have ha (p q) : pred S (f p) (f q) ↔ pred S p q := and_congr Iff.rfl (he _ _)
  rw [hitEvent,hitEvent,← transport (P := eventAt S plane C' T) hf (event_meas S plane_meas hc T).mem]
  apply measure_congr
  filter_upwards [plane_support] with ω hw
  have hs : f '' raw ω ⊆ space plane := by
    rintro _ ⟨p,h,rfl⟩; exact hp _ (hw h)
  apply propext
  rw [eventAt,eventAt,inter_eq_self_of_subset_left hw,
    inter_eq_self_of_subset_left hs,mapped_winners ha]
  constructor
  · rintro ⟨p,hp,hc,ht⟩
    exact ⟨_,⟨p,hp,rfl⟩,(hC p.1 (hw hp.1)).mpr hc,ht⟩
  · rintro ⟨_,⟨p,hp,rfl⟩,hc,ht⟩
    exact ⟨p,hp,(hC p.1 (hw hp.1)).mp hc,ht⟩

theorem shift_empty (S : Scene) (z : Point) (hc : MeasurableSet C) (hc' : MeasurableSet C')
    (he : ∀ p, translate z p ∈ C' ↔ p ∈ C) (T) :
    emptyProb S plane C T = emptyProb S plane C' T := by
  have h := invariant_hit (translate_preserves z) (fun _ h => h)
    (shift_hit (S := S) rfl z) hc' (fun p _ => he p) T
  have hh : hitProb S plane C T = hitProb S plane C' T := congrArg ENNReal.toReal h
  linarith only [prob_sum S plane_meas hc T,prob_sum S plane_meas hc' T,hh]

theorem shift_K (S : Scene) (z : Point) (hc : MeasurableSet C) (hc' : MeasurableSet C')
    (he : ∀ p, translate z p ∈ C' ↔ p ∈ C) (hd : MeasurableSet D) (hd' : MeasurableSet D')
    (hf : ∀ p, translate z p ∈ D' ↔ p ∈ D) (T) : K S plane C D T = K S plane C' D' T := by
  rw [union_formula S plane_meas hc hd,union_formula S plane_meas hc' hd',
    shift_empty S z hc hc' he,shift_empty S z hd hd' hf,
    shift_empty S z (hc.union hd) (hc'.union hd') (fun p => or_congr (he p) (hf p))]

theorem shift_ground (S : Scene) (x z : Point) (p : Pose) :
    translate z p ∈ ground S plane (x+z) ↔ p ∈ ground S plane x := by
  refine and_congr Iff.rfl ?_
  change (∃ q ∈ interior S.K, (poseMotion (translate z p)).apply q = x+z) ↔
    ∃ q ∈ interior S.K, (poseMotion p).apply q = x
  simp only [motion_translate,add_left_inj]

theorem cover_probability (S : Scene) (T x) : storm.real (cover S T x) = theta S T := by
  have he := invariant_hit (translate_preserves x) (fun _ h => h) (shift_hit (S := S) rfl x)
    (ground_meas S plane_meas (0+x)) (fun p _ => shift_ground S 0 x p) T
  rw [zero_add] at he
  exact congrArg ENNReal.toReal he.symm

theorem stationarity (S : Scene) (T x y) :
    cov (cover S T x) (cover S T y) = kernel S T (y-x) := by
  have h := shift_K S x (ground_meas S plane_meas 0) (ground_meas S plane_meas (0+x))
    (shift_ground S 0 x) (ground_meas S plane_meas (y-x))
    (ground_meas S plane_meas (y-x+x)) (shift_ground S (y-x) x) T
  rw [zero_add,sub_add_cancel] at h
  exact h.symm

end RsaFormal.ForceFront.Fluctuation
