import SoftShelteringPoissonRain.DiskDecision.PeakSums

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {z : Point} {s v h u δ : ℝ} {D : Set ℝ}

theorem pairSum_mono {D' : Set ℝ} (hd : D ⊆ D') (g : Point × Point → ℝ≥0∞) :
    pairSum z s v h D g ≤ pairSum z s v h D' g :=
  lintegral_mono fun _ => tally_mono (f := pairKey)
    (R := twoLabels z s v h D) (U := twoLabels z s v h D')
    (fun _ _ hh => ⟨hh.1,hh.2.1,hh.2.2.1,hd hh.2.2.2⟩) fun _ _ _ => le_rfl

theorem pairSum_bound (hb : ∀ q X, twoLabels z s v h D q X → gapSize (pairKey q) ≤ u) :
    pairSum z s v h D distanceCost ≤
      ENNReal.ofReal u * moment (twoLabels z s v h D) finish :=
  (average_by_labels (f := pairKey) (g := distanceCost) ENNReal.ofReal_ne_top
    (fun q X hh => ENNReal.ofReal_le_ofReal (hb q X hh))).trans
    (mul_le_mul_right (label_price (two_local z s v h D)) _)

theorem far_counts (hd : 0 < δ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ z s v h, v ∈ Icc 0 h → h ≤ ε →
      pairSum z s v h (Ici δ) (fun _ => 1) ≤ ENNReal.ofReal (C*v*h) ∧
      pairSum z s v h (Ici δ) distanceCost ≤ ENNReal.ofReal (C*v*h) := by
  obtain ⟨ε,C,he,hC,hb⟩ := far_moment hd
  refine ⟨ε,20*C,he,by positivity,fun z s v h hv hh => ?_⟩
  have ht := hb z s v h hv hh
  have hv' := hv.1
  have hh' := hv'.trans hv.2
  constructor
  · exact ((key_price (two_local z s v h (Ici δ)) _).trans ht).trans
      (ENNReal.ofReal_le_ofReal (by linarith only [show 0 ≤ C*v*h by positivity]))
  · refine ((pairSum_bound (u := 20) (fun _ _ hq => (two_dist hq).2)).trans
      (mul_le_mul_right ht _)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring

theorem joint_min (hu : 0 < u) : jointWidth h u ≤ 72 * min u (h/u) := by
  unfold jointWidth
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 72)]
  exact min_le_min (by linarith) (by rw [mul_div_assoc])

/-- Fourfold distance bands, with one radius allowed to be narrower.
The upper bounds therefore apply to the half-open twofold bands too. -/
theorem close_counts :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ z s v h u,
      v ∈ Icc 0 h → h ≤ ε → u ∈ Ioc 0 ε →
      pairSum z s v h (Ioc (u/4) u) (fun _ => 1) ≤
        ENNReal.ofReal (C*v*min u (h/u)*√u) ∧
      pairSum z s v h (Ioc (u/4) u) distanceCost ≤
        ENNReal.ofReal (C*v*h*√u) := by
  obtain ⟨ε,C,he,hC,hb⟩ := close_moment
  refine ⟨ε,72*C,he,by positivity,fun z s v h u hv hh hu => ?_⟩
  have hv' := hv.1
  have ht := hb z s v h u hv hh hu
  constructor
  · refine ((key_price (two_local z s v h (Ioc (u/4) u)) _).trans ht).trans
      (ENNReal.ofReal_le_ofReal ?_)
    linarith only [mul_le_mul_of_nonneg_left (joint_min (h := h) hu.1)
      (show 0 ≤ C*v*√u by positivity)]
  · refine ((pairSum_bound (u := u) (fun _ _ hq => hq.2.2.2.2)).trans
      (mul_le_mul_right ht _)).trans ?_
    rw [← ENNReal.ofReal_mul hu.1.le]
    apply ENNReal.ofReal_le_ofReal
    linarith only [mul_le_mul_of_nonneg_left (joint_bounds (hv.1.trans hv.2) hu.1).2.2
      (show 0 ≤ C*v*√u by positivity)]

theorem shell_counts :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ z s h u, h ∈ Icc 0 ε → u ∈ Ioc 0 ε →
      pairSum z s h h (Ioc (u/2) u) (fun _ => 1) ≤
        ENNReal.ofReal (C*h*min u (h/u)*√u) ∧
      pairSum z s h h (Ioc (u/2) u) distanceCost ≤ ENNReal.ofReal (C*h^2*√u) := by
  obtain ⟨ε,C,he,hC,hb⟩ := close_counts
  refine ⟨ε,C,he,hC,fun z s h u hh hu => ?_⟩
  have ht := hb z s h h u ⟨hh.1,le_rfl⟩ hh.2 hu
  have hs : Ioc (u/2) u ⊆ Ioc (u/4) u := Ioc_subset_Ioc (by linarith [hu.1]) le_rfl
  rw [sq,← mul_assoc]
  exact ⟨(pairSum_mono hs _).trans ht.1,(pairSum_mono hs _).trans ht.2⟩

end RsaFormal.ForceFront.DiskDecision
