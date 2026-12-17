import SoftShelteringPoissonRain.Fluctuation.FiniteTime.Labels

/-! # Why the interval multiplications need the probability range -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

variable {S : Scene} {R ε : ℝ}

/-- For every body a bounded target on the actual wall-free plane can
have terminal void probability zero. A proposal covering the origin
must be accepted or have an accepted blocker within three radii. -/
theorem plane_zero (hr : enclosing S R) :
    emptyProb S plane (plane ∩ around 0 (3*R)) ⊤ = 0 := by
  let D := ground S plane 0
  have h₀ := ground_setup hr plane_meas plane_turns 0
  have h : Setup S D D 0 R (2*R) :=
    ⟨h₀.target,turns_of_bounded h₀.bounded,h₀.target,Subset.rfl,h₀.encloses,h₀.reach,h₀.radius,h₀.distance⟩
  have hp : 0 < poseMeasure D := (ground_mass S 0).trans_gt
    (isOpen_interior.measure_pos volume S.solid)
  have ha := all_target h hp
  rw [emptyProb,measureReal_eq_zero_iff,measure_eq_zero_iff_ae_notMem] at ha ⊢
  filter_upwards [ha,regular S MeasurableSet.univ] with ω he hw
  obtain ⟨p,hp,hd,_⟩ := not_not.mp (show ¬¬ω ∈ hitEvent S D D ⊤ from he)
  have hi : p ∈ raw ω ∩ space plane := ⟨hp.1.1,hd.1⟩
  have hu : euclid p.1.2 0 ≤ R := h.encloses hd
  have hh := hw.1.sub (Y := raw ω ∩ space plane) inter_subset_left
  intro hn
  by_cases hw' : chosen S (raw ω ∩ space plane) p
  · exact hn ⟨p,⟨hi,hw'⟩,⟨hd.1,show euclid p.1.2 0 ≤ 3*R by linarith [h.radius]⟩,
      ENNReal.ofReal_lt_top⟩
  rw [decision hh hi] at hw'
  push Not at hw'
  obtain ⟨q,hq,hc,ha⟩ := hw'
  exact hn ⟨q,⟨hq,ha⟩,⟨hq.2,(euclid_tri _ p.1.2 _).trans
    ((add_le_add (h.reach (sym S hc.2)) hu).trans_eq (by ring))⟩,ENNReal.ofReal_lt_top⟩

theorem bad_upper (S : Scene) (he : 0 < ε) :
    ∃ C ⊆ plane, MeasurableSet C ∧ Bornology.IsBounded C ∧
      emptyProb S plane C ⊤ ∈ Icc (-ε) 0 ∧ emptyProb S plane (C ∪ C) ⊤ = 0 ∧
      (subtract ⟨-ε,0⟩ ⟨-ε,0⟩ ⟨0,0⟩).hi < K S plane C C ⊤ := by
  obtain ⟨r,_,h⟩ := exists_radius S
  have hm := plane_meas.inter (around_meas 0 (3*r))
  have hz := plane_zero h
  refine ⟨_,inter_subset_left,hm,around_bounded plane_turns _ _,?_,?_,?_⟩
  · rw [hz]; exact ⟨by linarith,le_rfl⟩
  · rwa [union_self]
  · rw [union_formula S plane_meas hm hm,union_self,hz,subtract]; dsimp; nlinarith

theorem bad_width (S : Scene) (C : Set Pose) (he : 0 < ε) :
    emptyProb S plane C 0 ∈ Icc 1 (1+ε) ∧
    emptyProb S plane (C ∪ C) 0 ∈ Icc 1 (1+ε) ∧
    3*ε < (subtract ⟨1,1+ε⟩ ⟨1,1+ε⟩ ⟨1,1+ε⟩).width := by
  rw [union_self,(zero_time _ _ _).2]
  simp only [mem_Icc,Estimate.width,subtract]; constructor
  · exact ⟨le_rfl,le_add_of_nonneg_right he.le⟩
  · exact ⟨⟨le_rfl,le_add_of_nonneg_right he.le⟩,by nlinarith⟩

end RsaFormal.ForceFront.Fluctuation
