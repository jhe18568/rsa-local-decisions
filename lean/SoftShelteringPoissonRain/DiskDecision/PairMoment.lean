import SoftShelteringPoissonRain.DiskDecision.PairRows
import SoftShelteringPoissonRain.DiskDecision.PairBound

/-! # Two different radius widths, priced at the latest of all six selected labels -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {z : Point} {s v h u δ : ℝ} {q : RowT 6} {X : Sky}

theorem two_far_mark (z s v h δ) :
    (twoLabels z s v h (Ici δ)).Records z finish (twoPeaks δ (widths2 (2*h) (2*v))) := by
  refine Rule.reporting (s := s) (two_local _ _ _ _ _) (fun _ _ => two_old) ?_
  rintro X _ q ⟨ha,hb,_,hd⟩ n b _ hs he
  obtain ⟨_,_,hw⟩ := ha.frame
  obtain ⟨_,_,hw'⟩ := hb.frame
  obtain ⟨l,hl⟩ := ha.place hs he hw
  obtain ⟨m,hm⟩ := hb.place hs he hw'
  refine mem_iUnion.mpr ⟨l,mem_iUnion.mpr ⟨m,fun _ hc hp =>
    ⟨⟨⟨hl.locus_mem hc hp,hm.locus_mem hc hp⟩,?_⟩,fits_prepend.mpr
      ⟨hm.radius_width hb.width,fun _ => hl.radius_width ha.width⟩⟩⟩⟩
  change δ ≤ euclid (pole l (coords z b)) (pole m (coords z b))
  rw [hl.at_pole,hm.at_pole,dist_shift]
  exact hd

def mixedWidths (v h u : ℝ) := widths3 (3*u) (jointWidth h u) (2*v)

/-- The first radius test can keep a narrower band v. The sum of the
two heights still pays the larger width h. -/
theorem two_close_mark (z s) (hv : v ≤ h) (hu : u ≤ 1/100) :
    (twoLabels z s v h (Ioc (u/4) u)).Records z finish
      (closePair (mixedWidths v h u)) := by
  refine Rule.reporting (s := s) (two_local _ _ _ _ _) (fun _ _ => two_old) ?_
  intro X hr q hq n b _ hs he
  obtain ⟨hap,hbp,hn,hd⟩ := hq
  obtain ⟨_,w,hw⟩ := hap.frame
  obtain ⟨_,w',hw'⟩ := hbp.frame
  let p := centerOf (corners leftFace q)
  let p' := centerOf (corners rightFace q)
  change p ≠ p' at hn
  change euclid p p' ∈ Ioc (u/4) u at hd
  have h₀ : 0 < euclid p p' := (euclid_nn _ _).lt_of_ne (Ne.symm (mt zero_iff.mp hn))
  have hu' := h₀.trans_le hd.2
  have ht : RegularRain (arena p) plane (X ∩ byTime s) :=
    (move_scene hr p).sub inter_subset_left
  have h₁ := hap.peak hr (p := p) (by change euclid p p ≤ _; rw [zero_dist]; norm_num) hw
  have h₂ := hbp.peak hr (p := p) (by
    change euclid p' p ≤ _
    rw [euclid_sym]; linarith [hd.2]) hw'
  obtain ⟨i,j,k,o,hij,hko,hik,hjo,ha,ha',hb⟩ := h₁.coalescing ht h₂ hn
    (u := euclid p p') ⟨by linarith,le_rfl⟩ (hd.2.trans hu) (hap.grow hv).band hbp.band
  obtain ⟨e,he₀,he₁⟩ := ordered_pair hij
  obtain ⟨g,hg₀,hg₁⟩ := ordered_pair hko
  obtain ⟨l,hl⟩ := hap.place hs he hw
  obtain ⟨_,hm⟩ := hbp.place hs he hw'
  have hl' := hl.permute e
  obtain ⟨m',hc,hm'⟩ := place_common hl' (hm.permute g) hn
    (by simp [he₀,hg₀,hik]) (by simp [he₁,hg₁,hjo])
  refine mem_iUnion.mpr ⟨⟨(l ∘ e,m'),hc⟩,fun _ ha'' hs' =>
    ⟨⟨hl'.locus_mem ha'' hs',hm'.locus_mem ha'' hs'⟩,fits_prepend.mpr
      ⟨?_,fits_prepend.mpr ⟨?_,fun _ => hl'.radius_width hap.width⟩⟩⟩⟩
  · rw [sub_zero,hl'.height,Function.comp_apply,Function.comp_apply,he₀,he₁]
    exact hb.trans (mul_le_mul_of_nonneg_left hd.2 (by norm_num))
  · simp only [sub_zero,sumScore,hl'.height,hm'.height,Function.comp_apply,he₀,he₁,hg₀,hg₁,
      ← hik,← hjo]
    refine le_min (ha'.trans (mul_le_mul_of_nonneg_left hd.2 (by norm_num))) (ha.trans ?_)
    rw [← mul_div_assoc,div_le_div_iff₀ h₀ hu']
    have hh : 0 < h := by linarith [hbp.high,hbp.band]
    nlinarith [hd.1]

theorem far_moment (hd : 0 < δ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ z s v h, v ∈ Icc 0 h → h ≤ ε →
      moment (twoLabels z s v h (Ici δ)) finish ≤ ENNReal.ofReal (C*v*h) := by
  obtain ⟨ε,C,he,hC,hb⟩ := (two_belts hd).real_moment costs_finite 6
  refine ⟨ε/2,4*C,by positivity,by positivity,fun z s v h hv hh => ?_⟩
  have h₁ : 2*h ∈ Icc 0 ε := by constructor <;> linarith [hv.1,hv.2]
  have h₂ : 2*v ∈ Icc 0 ε := by constructor <;> linarith [hv.1,hv.2]
  have ht := hb _ (tiny_two h₁ h₂) z _ (two_meas z s v h measurableSet_Ici)
    (two_local _ _ _ _ _) (two_far_mark _ _ _ _ _)
  rw [costs_widths2 h₁.1 h₂.1] at ht
  exact ht.trans_eq (by congr 1; ring)

theorem close_moment :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ z s v h u,
      v ∈ Icc 0 h → h ≤ ε → u ∈ Ioc 0 ε →
      moment (twoLabels z s v h (Ioc (u/4) u)) finish ≤
        ENNReal.ofReal (C*v*jointWidth h u*√u) := by
  obtain ⟨ε,C,he,hC,hb⟩ := close_belts.real_moment extra_finite 6
  refine ⟨min (1/100) (ε/3),4*C,by positivity,by positivity,fun z s v h u hv hh hu => ?_⟩
  have h₁ : 3*u ∈ Icc 0 ε :=
    ⟨by linarith [hu.1],by linarith [(le_min_iff.mp hu.2).2]⟩
  have h₂ : 2*v ∈ Icc 0 ε :=
    ⟨by linarith [hv.1],by linarith [hv.2,(le_min_iff.mp hh).2]⟩
  obtain ⟨hw,hw',_⟩ := joint_bounds (hv.1.trans hv.2) hu.1
  have ht := hb _ (tiny_three h₁ ⟨hw,hw'.trans h₁.2⟩ h₂) z _
    (two_meas z s v h measurableSet_Ioc) (two_local _ _ _ _ _)
    (two_close_mark _ _ hv.2 (le_min_iff.mp hu.2).1)
  rw [extra_widths3 hw h₂.1,sqrt_mul (by norm_num : (0:ℝ) ≤ 3)] at ht
  have he' : √(3:ℝ) ≤ 2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  exact ht.trans (ENNReal.ofReal_le_ofReal (by
    linarith only [mul_le_mul_of_nonneg_left he' (show 0 ≤ C*jointWidth h u*(2*v)*√u by
      have := hv.1; positivity)]))

end RsaFormal.ForceFront.DiskDecision
