import SoftShelteringPoissonRain.DiskDecision.Longest
import SoftShelteringPoissonRain.DiskDecision.BeltMoments

/-! # Counting single peaks and peaks with a small longest-chord height -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


theorem Estimable.real_moment {α : Type} {F : (α → ℝ) → Query}
    {B : (α → ℝ) → ℝ≥0∞} (hf : Estimable F B) (hb : ∀ w, B w ≠ ⊤)
    (n : ℕ) [NeZero n] :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ w, Tiny w ε → ∀ z (R : Rule n),
      R.Borel → R.Local z → R.Records z finish (F w) →
      moment R finish ≤ ENNReal.ofReal (C * (B w).toReal) :=
  real_moment_of hb n (hf.moment_bound n)

def threeLabels (z : Point) (s h : ℝ) : Rule 3 := AtPeak z s h id

def thinLabels (z : Point) (s h u : ℝ) : Rule 3 := fun q X =>
  threeLabels z s h q X ∧ thinAt u (corners id q)

def peakKey (q : RowT 3) := centerOf (corners id q)

theorem peakKey_meas : Measurable peakKey := centerOf_meas.comp (corners_meas _)

theorem three_meas (z s h) : (threeLabels z s h).Borel := atPeak_meas _ _ _ _
theorem three_local (z s h) : (threeLabels z s h).Local z := fun _ _ hp => hp.nearby

theorem thin_meas (z s h u) : (thinLabels z s h u).Borel :=
  Measurable.and (three_meas _ _ _) ((thinAt_meas u).comp ((corners_meas _).comp measurable_fst))

theorem thin_local (z s h u) : (thinLabels z s h u).Local z := fun _ _ hp => hp.1.nearby

theorem three_mark (z s h) :
    (threeLabels z s h).Records z finish (onePeak (oneRow (2*h))) := by
  refine Rule.reporting (s := s) (three_local _ _ _) (fun _ _ hp i => (hp.old i).2) ?_
  intro X _ q hp m u _ h₁ h₂
  obtain ⟨_,w,hw⟩ := hp.frame
  obtain ⟨l,hl⟩ := hp.place h₁ h₂ hw
  exact mem_iUnion.mpr ⟨l,fun _ hc hd => ⟨hl.locus_mem hc hd,fun _ => hl.radius_width hp.width⟩⟩

theorem thin_mark (z s h u) :
    (thinLabels z s h u).Records z finish (nearlyFlat (widths2 (3*u) (2*h))) := by
  refine Rule.reporting (s := s) (thin_local _ _ _ _) (fun _ _ hp i => (hp.1.old i).2) ?_
  rintro X _ q ⟨hp,ht⟩ m b _ h₁ h₂
  obtain ⟨hr,w,hw⟩ := hp.frame
  obtain ⟨i,j,hij,hb⟩ := hw.det_le hr.2 ht
  obtain ⟨e,h₀,h₃⟩ := ordered_pair hij
  obtain ⟨l,hl⟩ := hp.place h₁ h₂ hw
  have hu := hl.permute e
  refine mem_iUnion.mpr ⟨_,fun _ hc hd => ⟨hu.locus_mem hc hd,
    fits_prepend.mpr ⟨?_,fun _ => hu.radius_width hp.width⟩⟩⟩
  simpa only [sub_zero,hu.height,Function.comp_apply,h₀,h₃] using hb

theorem three_moment :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ z s h, h ∈ Icc 0 ε →
      moment (threeLabels z s h) finish ≤ ENNReal.ofReal (C*h) := by
  obtain ⟨ε,C,he,hC,hb⟩ := one_belts.real_moment costs_finite 3
  refine ⟨ε/2,2*C,by positivity,by positivity,fun z s h hh => ?_⟩
  have hw : Tiny (oneRow (2*h)) ε := fun i => by
    unfold oneRow
    constructor <;> linarith [hh.1,hh.2]
  have ht := hb _ hw z _ (three_meas z s h) (three_local _ _ _) (three_mark _ _ _)
  rw [costs_one,ENNReal.toReal_ofReal (by linarith [hh.1])] at ht
  exact ht.trans_eq (by congr 1; ring)

theorem thin_moment :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ z s h u, h ∈ Icc 0 ε → 0 ≤ u →
      moment (thinLabels z s h u) finish ≤ ENNReal.ofReal (C*h*u) := by
  obtain ⟨ε,C,he,hC,hb⟩ := flat_belts.real_moment costs_finite 3
  obtain ⟨δ,D,hd,hD,hg⟩ := three_moment
  refine ⟨min δ (ε/2),6*C+3*D/ε,by positivity,by positivity,fun z s h u hh hu => ?_⟩
  have hv := hh.1
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hh.2
  rcases le_total (3*u) ε with hl|hl
  · have hw := tiny_two ⟨by positivity,hl⟩ (show 2*h ∈ Icc 0 ε from
      ⟨by positivity,by linarith⟩)
    have ht := hb _ hw z _ (thin_meas z s h u) (thin_local _ _ _ _) (thin_mark _ _ _ _)
    rw [costs_widths2 (by positivity) (by positivity)] at ht
    exact ht.trans (ENNReal.ofReal_le_ofReal (by
      linarith only [show 0 ≤ 3*D/ε*h*u by positivity]))
  · have ht := moment_subset (R := thinLabels z s h u) (U := threeLabels z s h)
      (fun _ _ hx => hx.1) finish
    refine (ht.trans (hg z s h ⟨hv,h₁⟩)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hm : D ≤ 3*D/ε*u := by
      rw [div_mul_eq_mul_div,le_div_iff₀ he]
      nlinarith
    linarith only [mul_le_mul_of_nonneg_right hm hv,show 0 ≤ 6*C*h*u by positivity]

end RsaFormal.ForceFront.DiskDecision
