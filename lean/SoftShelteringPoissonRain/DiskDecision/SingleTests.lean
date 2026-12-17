import SoftShelteringPoissonRain.DiskDecision.Criteria

/-! # Instantiating the rank test for active, flat and already filled circles -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {ι : Type} [Fintype ι] [LinearOrder ι]

theorem single_test (R : ℝ) (l : Face ι) :
    Criterion (locus R l univ) (oneRow (radiusScore l)) (oneRow (1/2)) standard := by
  refine ⟨locus_compact _ _ _,fun _ h _ => radius_smooth (locus_area h),?_⟩
  intro x hx he
  obtain ⟨⟨w,hw⟩,hp⟩ := unit_locus hx (he ())
  refine ⟨(locus_iff.mp hx).2.1.injective,fun E h => ?_⟩
  rw [one_grad,singleton_union,support_grad hw,Fintype.card_unit,standard,bonus]
  have hr := radius_rank h hw.radial_force (EmptyAt.ne (fun i => hp i trivial))
  omega

theorem flat_test (R : ℝ) (l : Face ι) :
    Criterion (locus R l univ) (prepend (heightScore l) (oneRow (radiusScore l)))
      (prepend 0 (oneRow (1/2))) standard := by
  refine ⟨locus_compact _ _ _,?_,?_⟩
  · rintro x hx (_|_)
    · exact height_smooth (locus_area hx)
    · exact radius_smooth (locus_area hx)
  · intro x hx he
    obtain ⟨⟨w,hw⟩,hp⟩ := unit_locus hx (he (some ()))
    refine ⟨(locus_iff.mp hx).2.1.injective,fun E h => ?_⟩
    rw [prepend_grad,one_grad,insert_union,singleton_union,Fintype.card_option,Fintype.card_unit,
      standard,bonus]
    have hr := single_flat_rank h (fun i => hp i trivial) hw (he none)
    omega

theorem single_ground (R : ℝ) (l : Face ι) :
    Criterion (locus R l univ) (prepend (groundScore l) (oneRow (radiusScore l)))
      (prepend (1/8) (oneRow (1/2))) standard :=
  (single_test R l).ground (fun _ hx => locus_area hx) (fun _ => radius_invariant _)

theorem flat_ground (R : ℝ) (l : Face ι) :
    Criterion (locus R l univ)
      (prepend (groundScore l) (prepend (heightScore l) (oneRow (radiusScore l))))
      (prepend (1/8) (prepend 0 (oneRow (1/2)))) standard := by
  apply (flat_test R l).ground (fun _ hx => locus_area hx)
  rintro (_|_)
  · exact height_invariant l
  · exact radius_invariant l

/-- The designated label y is the only one whose distance is constrained.
The first test pays late depth at y. The second retains the overall depth. -/
theorem later_tests (R : ℝ) (l : Face ι) (y : ι) :
    Criterion (locus R l {y}) (oneRow (radiusScore l)) (oneRow (1/2)) (specific y) ∧
    Criterion (locus R l {y}) (oneRow (radiusScore l)) (oneRow (1/2)) bonus := by
  constructor
  all_goals
    refine ⟨locus_compact _ _ _,fun _ h _ => radius_smooth (locus_area h),?_⟩
    intro x hx he
    obtain ⟨⟨w,hw⟩,hp⟩ := unit_locus hx (he ())
    have hy : x y ≠ pole l x := by
      intro h
      have hh := hp y rfl
      rw [h,zero_dist] at hh
      norm_num at hh
    refine ⟨(locus_iff.mp hx).2.1.injective,fun E h => ?_⟩
    rw [one_grad,singleton_union,support_grad hw,Fintype.card_unit]
    obtain ⟨h₁,h₂⟩ := late_rank hw.radial_force h hy
  · unfold specific
    omega
  · rcases E.eq_empty_or_nonempty with he|hne
    · have hh : bonus E = 0 := by simp [bonus,he,heads]
      omega
    · rw [bonus_pos hne]
      exact h₂ hne

end RsaFormal.ForceFront.DiskDecision
