import SoftShelteringPoissonRain.DiskDecision.SingleTests

/-! # The separated pair locus and the exact shared-chord limit -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {ι : Type} [Fintype ι]

def splitLocus (R δ : ℝ) (l m : Face ι) :=
  (locus R l univ ∩ locus R m univ) ∩
    {x | δ ≤ euclid (pole l x) (pole m x)}

theorem split_compact (R δ : ℝ) (l m : Face ι) : IsCompact (splitLocus R δ l m) := by
  have hk := (locus_compact R l univ).inter (locus_compact R m univ)
  have he : ContinuousOn (fun x => euclid (pole l x) (pole m x))
      (locus R l univ ∩ locus R m univ) := by
    have ht : Continuous (fun p : Point × Point => euclid p.1 p.2) :=
      dist_cont continuous_fst continuous_snd
    intro x hx
    exact (ht.continuousAt.comp (((pole_smooth (locus_area hx.1)).continuousAt).prodMk_nhds
      ((pole_smooth (locus_area hx.2)).continuousAt))).continuousWithinAt
  exact hk.of_isClosed_subset
    (he.preimage_isClosed_of_isClosed hk.isClosed (isClosed_Ici (a := δ))) inter_subset_left

variable {l m : Face ι} {x : Table ι}

structure Shared (l m : Face ι) : Prop where
  first : m 0 = l 0
  second : m 1 = l 1
  third : l 2 ≠ m 2

omit [Fintype ι] in
theorem Shared.limit (h : Shared l m) {R} (hx : x ∈ locus R l univ ∩ locus R m univ)
    (hr : radiusScore l x = 1/2) (hs : sumScore l m x = 0) (ha : heightScore l x = 0) :
    ∃ w v, Support (pole l x) 1 (x ∘ l) w ∧ Support (pole l x) 1 (x ∘ m) v ∧
      EmptyAt x (pole l x) ∧ heightScore m x = 0 := by
  have hb : heightScore m x = 0 := by rw [sumScore,ha,zero_add] at hs; exact hs
  obtain ⟨⟨w,hw⟩,he⟩ := unit_locus hx.1 hr
  obtain ⟨_,_,q,r,v,_,hv,_⟩ := locus_iff.mp hx.2
  have hp := (support_chart hv).2.1
  have hq (j) : euclid q (x (m j)) = r := hv.radial j
  have h₀ := hq 0
  have h₁ := hq 1
  rw [h.first] at h₀
  rw [h.second] at h₁
  have hd := chord_difference ((hw.radial 0).trans (hw.radial 1).symm)
    (h₀.trans h₁.symm)
  rw [heightScore,hp,h.first,h.second] at hb
  change |heightScore l x - altitude q (x (l 0)) (x (l 1))| = _ at hd
  rw [ha,hb,sub_zero,abs_zero] at hd
  have hn : euclid (x (l 1)) (x (l 0)) ≠ 0 := (zero_lt_one.trans_le
    (hw.sep 1 0 (by decide))).ne'
  have he' : pole l x = q := zero_iff.mp ((mul_eq_zero.mp hd.symm).resolve_left hn)
  rw [← he'] at h₀ hv
  have hr' : r = 1 := h₀.symm.trans (hw.radial 0)
  rw [hr'] at hv
  exact ⟨w,v,hw,hv,fun i => he i trivial,by rw [heightScore,hp,h.first,h.second]; exact hb⟩

variable [LinearOrder ι]

theorem separated_test (R : ℝ) {δ : ℝ} (hδ : 0 < δ) (l m : Face ι) :
    Criterion (splitLocus R δ l m) (prepend (radiusScore m) (oneRow (radiusScore l)))
      (prepend (1/2) (oneRow (1/2))) standard := by
  refine ⟨split_compact _ _ _ _,?_,?_⟩
  · rintro x hx (_|_)
    · exact radius_smooth (locus_area hx.1.2)
    · exact radius_smooth (locus_area hx.1.1)
  · intro x hx he
    obtain ⟨⟨w,hw⟩,hp⟩ := unit_locus hx.1.1 (he (some ()))
    obtain ⟨⟨v,hv⟩,hq⟩ := unit_locus hx.1.2 (he none)
    have hs := (locus_iff.mp hx.1.1).2.1
    have hd : pole l x ≠ pole m x := mt zero_iff.mpr (hδ.trans_le hx.2).ne'
    refine ⟨hs.injective,fun E h => ?_⟩
    rw [prepend_grad,one_grad,insert_union,singleton_union,Fintype.card_option,Fintype.card_unit,
      standard,bonus,support_grad hw,support_grad hv]
    have hr := separated_rank h hs hd (fun i => hp i trivial) (fun i => hq i trivial) hw.radial_force
      hv.radial_force
    omega

end RsaFormal.ForceFront.DiskDecision
