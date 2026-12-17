import SoftShelteringPoissonRain.Front.Geometry

/-! # Translation of the horizontal coordinate and Borel slices -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Scene

open SoftSheltering

abbrev transverse : Measure (ℝ × ℝ) := orientMeasure.prod volume

/-- (cut, angle, height) to (angle, horizontal translation, height). -/
def atEdge (s : ℝ → ℝ) (x : ℝ) (z : ℝ × ℝ) : Pose := (z.1,x - s z.1,z.2)

theorem edge_at (s : ℝ → ℝ) (x : ℝ) (z : ℝ × ℝ) : edge s (atEdge s x z) = x := by
  simp [atEdge,edge]

theorem atEdge_meas {s : ℝ → ℝ} (hs : Measurable s) :
    Measurable (fun z : ℝ × (ℝ × ℝ) => atEdge s z.1 z.2) :=
  measurable_snd.fst.prodMk ((measurable_fst.sub (hs.comp measurable_snd.fst)).prodMk
    measurable_snd.snd)

def coords {s : ℝ → ℝ} (hs : Measurable s) : (ℝ × (ℝ × ℝ)) ≃ᵐ Pose where
  toFun z := atEdge s z.1 z.2
  invFun p := (edge s p,p.1,p.2.2)
  left_inv z := by simp [atEdge,edge]
  right_inv p := by simp [atEdge,edge]
  measurable_toFun := atEdge_meas hs
  measurable_invFun := (measurable_snd.fst.add (hs.comp measurable_fst)).prodMk
    (measurable_fst.prodMk measurable_snd.snd)

/-- The Jacobian is one just by translation in u at fixed angle. -/
theorem coords_preserving {s : ℝ → ℝ} (hs : Measurable s) :
    MeasurePreserving (coords hs) (volume.prod transverse) poseMeasure := by
  refine ⟨(coords hs).measurable, Measure.ext_of_lintegral _ (fun f hf => ?_)⟩
  rw [lintegral_map hf (coords hs).measurable]
  have hm : Measurable (fun z : ℝ × ℝ => ∫⁻ v : ℝ, f (z.2,z.1 - s z.2,v)) :=
    (hf.comp (measurable_fst.snd.prodMk
      ((measurable_fst.fst.sub (hs.comp measurable_fst.snd)).prodMk
        measurable_snd))).lintegral_prod_right'
  have h (x : ℝ) : Measurable (fun z => f (atEdge s x z)) :=
    hf.comp ((atEdge_meas hs).comp measurable_prodMk_left)
  rw [lintegral_prod (fun a => f ((coords hs) a)) (hf.comp (coords hs).measurable).aemeasurable]
  change (∫⁻ x : ℝ, ∫⁻ z, f (atEdge s x z) ∂transverse) = _
  simp_rw [show ∀ x, (∫⁻ z, f (atEdge s x z) ∂transverse) =
      ∫⁻ θ, ∫⁻ v : ℝ, f (θ,x - s θ,v) ∂volume ∂orientMeasure from fun x =>
        lintegral_prod _ (h x).aemeasurable]
  rw [lintegral_lintegral_swap (f := fun x θ => ∫⁻ v : ℝ, f (θ,x - s θ,v)) hm.aemeasurable,
    lintegral_prod _ hf.aemeasurable]
  apply lintegral_congr
  intro θ
  rw [Measure.volume_eq_prod ℝ ℝ, lintegral_prod (fun y => f (θ,y))
    (hf.comp (measurable_prodMk_left (x := θ))).aemeasurable]
  exact lintegral_sub_right_eq_self (μ := volume) (fun u : ℝ => ∫⁻ v : ℝ, f (θ,u,v)) (s θ)

variable (S : Scene)

/-- λ applied to a test, with exactly the chosen representative of F. -/
def slice (s : ℝ → ℝ) (x : ℝ) (f : Pose → ℝ) :=
  ∫ z, S.F.indicator f (atEdge s x z) ∂transverse

theorem slice_meas {s : ℝ → ℝ} (hs : Measurable s) {f : Pose → ℝ} (hf : Measurable f) :
    Measurable (fun x => S.slice s x f) :=
  ((hf.indicator S.borel).comp (atEdge_meas hs)).stronglyMeasurable.integral_prod_right'.measurable

theorem slice_integral {s : ℝ → ℝ} (hs : Measurable s) {f : Pose → ℝ}
    (hf : Integrable f S.window.μ) :
    (∫ p, f p ∂S.window.μ) = ∫ x, S.slice s x f := by
  have h : Integrable (S.F.indicator f) poseMeasure := (integrable_indicator_iff S.borel).mpr hf
  change (∫ p in S.F, f p ∂poseMeasure) = _
  rw [← integral_indicator S.borel, ← (coords_preserving hs).integral_comp' _,
    integral_prod (fun a => S.F.indicator f ((coords hs) a))
      ((coords_preserving hs).integrable_comp_of_integrable h)]
  rfl

theorem slice_set {s : ℝ → ℝ} (hs : Measurable s) {f : Pose → ℝ} (hf : Integrable f S.window.μ)
    {I : Set ℝ} (hI : MeasurableSet I) :
    (∫ p, if edge s p ∈ I then f p else 0 ∂S.window.μ) = ∫ x in I, S.slice s x f := by
  have hm : Measurable (edge s) := measurable_snd.fst.add (hs.comp measurable_fst)
  change (∫ p, (edge s ⁻¹' I).indicator f p ∂S.window.μ) = _
  rw [S.slice_integral hs (hf.indicator (hI.preimage hm)), ← integral_indicator hI]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ I <;> simp [slice,indicator,edge_at,hx]

theorem edge_null {s : ℝ → ℝ} (hs : Measurable s) (u : ℝ) :
    S.window.μ (edge s ⁻¹' {u}) = 0 := by
  have hm : Measurable (edge s) := measurable_snd.fst.add (hs.comp measurable_fst)
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  rw [← integral_indicator_one ((measurableSet_singleton u).preimage hm)]
  exact (S.slice_set hs (integrable_const 1) (measurableSet_singleton u)).trans (by simp)

theorem right_null (u : ℝ) : S.window.μ (S.window.right ⁻¹' {u}) = 0 :=
  S.edge_null S.hi_continuous.measurable u

theorem left_null (u : ℝ) : S.window.μ (S.window.left ⁻¹' {u}) = 0 :=
  S.edge_null S.lo_continuous.measurable u

/-- A fixed finite envelope for all horizontal sections of the domain. -/
def strip : Set (ℝ × ℝ) :=
  let R := S.bounded.exists_norm_le.choose
  univ ×ˢ Icc (-R) R

theorem strip_meas : MeasurableSet S.strip := MeasurableSet.univ.prod measurableSet_Icc

theorem strip_finite : transverse S.strip ≠ ∞ := by
  simp only [strip,transverse,Measure.prod_prod,measure_univ,one_mul,Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

theorem in_strip {s : ℝ → ℝ} {x : ℝ} {z : ℝ × ℝ} (h : atEdge s x z ∈ S.F) :
    z ∈ S.strip := by
  have hm := S.bounded.exists_norm_le.choose_spec _ h
  rw [Prod.norm_def, Prod.norm_def] at hm
  exact ⟨trivial, abs_le.mp (by simpa only [Real.norm_eq_abs,atEdge] using
    (max_le_iff.mp (max_le_iff.mp hm).2).2)⟩

def width := transverse.real S.strip

theorem width_nonneg : 0 ≤ S.width := measureReal_nonneg

theorem slice_on_strip (s : ℝ → ℝ) (x : ℝ) (f : Pose → ℝ) :
    S.slice s x f = ∫ z in S.strip, S.F.indicator f (atEdge s x z) ∂transverse := by
  rw [← integral_indicator S.strip_meas]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ S.strip
  · rw [indicator_of_mem hz]
  · rw [indicator_of_notMem hz,indicator_of_notMem (mt S.in_strip hz)]

theorem slice_bound (s : ℝ → ℝ) (x : ℝ) {f : Pose → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ p, |f p| ≤ B) : |S.slice s x f| ≤ B * S.width := by
  let _ : IsFiniteMeasure (transverse.restrict S.strip) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr S.strip_finite⟩
  rw [S.slice_on_strip, ← Real.norm_eq_abs, width, ← measureReal_restrict_apply_univ]
  apply norm_integral_le_of_norm_le_const
  filter_upwards with z
  rw [Real.norm_eq_abs]
  by_cases hz : atEdge s x z ∈ S.F
  · rw [indicator_of_mem hz]; exact h _
  · rw [indicator_of_notMem hz,abs_zero]; exact hB

end RsaFormal.ForceFront.Scene
