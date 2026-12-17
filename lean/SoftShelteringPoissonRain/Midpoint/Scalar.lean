import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Composite midpoint error from adjacent secants

No second derivative is assumed. On each half interval the chord majorises
the integrand. The two half-chord slopes contribute their difference times
the squared length divided by eight. Convexity telescopes these differences
even across a nondifferentiable midpoint and for unequal interval lengths.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace RsaFormal.ForceFront.Midpoint

abbrev Cells := List (ℝ × ℝ)

/-- Consecutive intervals with strictly positive lengths bounded by h. -/
inductive Mesh (h : ℝ) : ℝ → ℝ → Cells → Prop
  | nil (x : ℝ) : Mesh h x x []
  | cons {x y z : ℝ} {l : Cells} (pos : x < y) (step : y - x ≤ h)
      (tail : Mesh h y z l) : Mesh h x z ((x,y) :: l)

def rule (f : ℝ → ℝ) : Cells → ℝ
  | [] => 0
  | (a,b) :: l => (b-a) * f ((a+b)/2) + rule f l

/-- Unnormalised time measure, one atom of mass b-a per interval. -/
def nodes : Cells → Measure ℝ
  | [] => 0
  | (a,b) :: l => ENNReal.ofReal (b-a) • Measure.dirac ((a+b)/2) + nodes l

instance nodes_finite (l : Cells) : IsFiniteMeasure (nodes l) := by
  induction l with
  | nil => rw [nodes]; infer_instance
  | cons c l ih =>
    obtain ⟨a,b⟩ := c
    constructor
    rw [nodes,Measure.add_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,ih.measure_univ_lt_top⟩

theorem bounded_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hm : Measurable f) {K : ℝ}
    (hf : ∀ x, f x ∈ Icc 0 K) : Integrable f μ :=
  (integrable_const K).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (Real.norm_of_nonneg (hf x).1).trans_le (hf x).2)

variable {a b h : ℝ} {l : Cells} {f : ℝ → ℝ}

theorem rule_integral (hl : Mesh h a b l) (hm : Measurable f) {K : ℝ}
    (hf : ∀ x, f x ∈ Icc 0 K) : (∫ t, f t ∂nodes l) = rule f l := by
  induction hl with
  | nil => simp [nodes,rule]
  | @cons x y z l hxy _ _ ih =>
    have hi : Integrable f (ENNReal.ofReal (y-x) • Measure.dirac ((x+y)/2)) :=
      (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
    rw [nodes,rule,integral_add_measure hi (bounded_integrable hm hf), integral_smul_measure,
      integral_dirac, ENNReal.toReal_ofReal (sub_nonneg.mpr hxy.le),smul_eq_mul,ih]

private theorem symmetric_bounds (hc : ConvexOn ℝ (Ici 0) f)
    (ha : 0 ≤ a) (hab : a < b) {x : ℝ} (hx : x ∈ Icc a b) :
    2 * f ((a+b)/2) ≤ f x + f (a+b-x) ∧ f x + f (a+b-x) ≤ f a + f b := by
  have hb := ha.trans hab.le
  have h₁ := hc.2 (show x ∈ Ici 0 from ha.trans hx.1)
    (show a+b-x ∈ Ici 0 from by rw [mem_Ici]; linarith [hx.2])
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    show (1:ℝ)/2*x + 1/2*(a+b-x) = (a+b)/2 by ring] at h₁
  refine ⟨by linarith only [h₁],?_⟩
  let u := (b-x)/(b-a)
  let v := (x-a)/(b-a)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hab.le)
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hab.le)
  have hd := sub_pos.mpr hab
  have huv : u + v = 1 := by unfold u v; field_simp; ring
  have h₂ := hc.2 (show a ∈ Ici 0 from ha) (show b ∈ Ici 0 from hb) hu hv huv
  have h₃ := hc.2 (show b ∈ Ici 0 from hb) (show a ∈ Ici 0 from ha) hu hv huv
  simp only [smul_eq_mul] at h₂ h₃
  rw [show u*a + v*b = x by unfold u v; field_simp; ring] at h₂
  rw [show u*b + v*a = a+b-x by unfold u v; field_simp; ring] at h₃
  convert add_le_add h₂ h₃ using 1
  linear_combination -(f a + f b) * huv

private theorem int_on (hm : Measurable f) {K : ℝ} (hf : ∀ x, f x ∈ Icc 0 K) (x y : ℝ) :
    IntervalIntegrable f volume x y :=
  intervalIntegrable_iff.mpr (by
    unfold uIoc
    exact bounded_integrable hm hf)

private theorem trap (hc : ConvexOn ℝ (Ici 0) f) (hm : Measurable f)
    {K : ℝ} (hf : ∀ x, f x ∈ Icc 0 K) (ha : 0 ≤ a) (hab : a < b) :
    (b-a) * f ((a+b)/2) ≤ (∫ t in a..b, f t) ∧
      (∫ t in a..b, f t) ≤ (b-a) * (f a + f b) / 2 := by
  have hi := int_on hm hf a b
  have hj := int_on (f := fun t => f (a+b-t)) (hm.comp (measurable_const.sub measurable_id))
    (fun t => hf (a+b-t)) a b
  have he : (∫ t in a..b, f t + f (a+b-t)) = (∫ t in a..b, f t) + ∫ t in a..b, f t := by
    rw [intervalIntegral.integral_add hi hj, intervalIntegral.integral_comp_sub_left,
      add_sub_cancel_right,add_sub_cancel_left]
  have hl := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const (hi.add hj)
    (fun _ ht => (symmetric_bounds hc ha hab ht).1)
  have hu := intervalIntegral.integral_mono_on hab.le (hi.add hj) intervalIntegrable_const
    (fun _ ht => (symmetric_bounds hc ha hab ht).2)
  rw [intervalIntegral.integral_const,smul_eq_mul,he] at hl hu
  constructor <;> linarith only [hl,hu]

def secant (f : ℝ → ℝ) (x y : ℝ) := (f y - f x) / (y-x)

theorem cell_error (hc : ConvexOn ℝ (Ici 0) f) (hm : Measurable f)
    {K : ℝ} (hf : ∀ x, f x ∈ Icc 0 K) (ha : 0 ≤ a) (hab : a < b) (hs : b-a ≤ h) :
    (∫ t in a..b, f t) - (b-a) * f ((a+b)/2) ∈
      Icc 0 (h^2/8 * (secant f ((a+b)/2) b - secant f a ((a+b)/2))) := by
  let m := (a+b)/2
  have ham : a < m := by unfold m; linarith
  have hmb : m < b := by unfold m; linarith
  have hlo := (trap hc hm hf ha hab).1
  have h₁ := (trap hc hm hf ha ham).2
  have h₂ := (trap hc hm hf (ha.trans ham.le) hmb).2
  have h₃ : secant f a m ≤ secant f m b :=
    hc.slope_mono_adjacent ha (ha.trans hab.le) ham hmb
  refine ⟨sub_nonneg.mpr hlo,?_⟩
  calc
    _ ≤ (m-a) * (f a + f m) / 2 + (b-m) * (f m + f b) / 2 - (b-a) * f m := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (int_on hm hf a m) (int_on hm hf m b)]
      exact sub_le_sub (add_le_add h₁ h₂) le_rfl
    _ = (b-a)^2/8 * (secant f m b - secant f a m) := by
      unfold secant
      rw [show b-m = (b-a)/2 by unfold m; ring, show m-a = (b-a)/2 by unfold m; ring]
      have hpos := sub_pos.mpr hab
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hab.le) hs 2) (by norm_num))
      (sub_nonneg.mpr h₃)

private theorem composite (hc : ConvexOn ℝ (Ici 0) f) (hm : Measurable f)
    {K : ℝ} (hf : ∀ x, f x ∈ Icc 0 K) (hd : AntitoneOn f (Ici 0))
    (hl : Mesh h a b l) (ha : 0 ≤ a) {u : ℝ} (hu : u ≤ 0)
    (hs : ∀ t, a < t → u ≤ secant f a t) :
    (∫ t in a..b, f t) - rule f l ∈ Icc 0 (h^2/8 * (-u)) := by
  induction hl generalizing u with
  | nil => simp [rule, mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ h^2/8) hu]
  | @cons x y z l hxy hstep _ ih =>
    let m := (x+y)/2
    have hxm : x < m := by unfold m; linarith
    have hmy : m < y := by unfold m; linarith
    have h0m := ha.trans hxm.le
    have h0y := ha.trans hxy.le
    have hv : secant f m y ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hd h0m h0y hmy.le)) (sub_nonneg.mpr hmy.le)
    have htail := ih h0y hv fun t ht => hc.slope_mono_adjacent h0m (h0y.trans ht.le) hmy ht
    have hcell := cell_error hc hm hf ha hxy hstep
    rw [rule,← intervalIntegral.integral_add_adjacent_intervals (int_on hm hf x y) (int_on hm hf y z)]
    have hmul := mul_le_mul_of_nonneg_left (hs m hxm) (by positivity : 0 ≤ h^2/8)
    unfold m at hmul htail
    exact ⟨by linarith only [hcell.1,htail.1], by linarith only [hcell.2,htail.2,hmul]⟩

/-- Scalar certificate in terms of a supporting slope at zero. -/
theorem midpoint_error (hl : Mesh h 0 b l) (hb : 0 ≤ b) (hc : ConvexOn ℝ (Ici 0) f)
    (hm : Measurable f) {K : ℝ} (hf : ∀ x, f x ∈ Icc 0 K)
    (hd : AntitoneOn f (Ici 0)) {L : ℝ} (hL : 0 ≤ L)
    (hs : ∀ t, 0 < t → f 0 - L*t ≤ f t) :
    (∫ t in Ioo 0 b, f t) - (∫ t, f t ∂nodes l) ∈ Icc 0 (h^2/8 * L) := by
  have hlo (t) (ht : 0 < t) : -L ≤ secant f 0 t := by
    rw [secant,sub_zero,le_div_iff₀ ht]
    linarith only [hs t ht]
  rw [rule_integral hl hm hf, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb]
  simpa only [neg_neg] using composite hc hm hf hd hl le_rfl (neg_nonpos.mpr hL) hlo

/-- Positivity of the error also applies to frozen-coordinate costs.
No slope bound is needed for this direction. -/
theorem midpoint_le (hl : Mesh h a b l) (ha : 0 ≤ a) (hab : a ≤ b)
    (hc : ConvexOn ℝ (Ici 0) f) (hm : Measurable f) {K : ℝ} (hf : ∀ x, f x ∈ Icc 0 K) :
    (∫ t, f t ∂nodes l) ≤ ∫ t in Ioo a b, f t := by
  rw [rule_integral hl hm hf, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  clear hab
  induction hl with
  | nil => simp [rule]
  | @cons x y z l hxy _ _ ih =>
    rw [rule, ← intervalIntegral.integral_add_adjacent_intervals (int_on hm hf x y) (int_on hm hf y z)]
    exact add_le_add (trap hc hm hf ha hxy).1 (ih (ha.trans hxy.le))

end RsaFormal.ForceFront.Midpoint
