import SoftShelteringPoissonRain.Midpoint.Error

/-! # Midpoint quadrature with a relative step at late times

A discrete supporting-line argument replaces integration by parts against
a second derivative measure. It includes corners at any clock, even knots.
-/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Late
open Midpoint

variable {a d h b t₀ : ℝ} {l : Cells} {f : ℝ → ℝ}

/-- A late bin starting at x may have length x/b. An early bin may
have length t₀/b. Mesh supplies ordering and the endpoints separately. -/
def Relative (t₀ b : ℝ) (l : Cells) :=
  ∀ I ∈ l, b * (I.2 - I.1) ≤ max t₀ I.1

private theorem supporting (hc : ConvexOn ℝ (Ici 0) f) (hd : AntitoneOn f (Ici 0))
    (hy : 0 < d) : ∃ v : ℝ, v ≤ 0 ∧
      (∀ t, 0 ≤ t → t < d → secant f t d ≤ v) ∧
      (∀ t, d < t → v ≤ secant f d t) := by
  let A := {u | ∃ x, 0 ≤ x ∧ x < d ∧ u = secant f x d}
  have hA : A.Nonempty := ⟨_,0,le_rfl,hy,rfl⟩
  have h0 (u) (hu : u ∈ A) : u ≤ 0 := by
    obtain ⟨x,hx,hxy,rfl⟩ := hu
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hd hx hy.le hxy.le))
      (sub_nonneg.mpr hxy.le)
  refine ⟨sSup A,csSup_le hA h0,fun t ht he => le_csSup ⟨0,fun _ => h0 _⟩
    ⟨t,ht,he,rfl⟩,fun t ht => csSup_le hA ?_⟩
  rintro u ⟨x,hx,hxy,rfl⟩
  exact hc.slope_mono_adjacent hx (hy.trans ht).le hxy ht

private theorem interval_ok {K : ℝ} (hm : Measurable f) (hf : ∀ t, f t ∈ Icc 0 K)
    (a d : ℝ) : IntervalIntegrable f volume a d := by
  rw [intervalIntegrable_iff]
  unfold uIoc
  exact bounded_integrable hm hf

private def reserve (t₀ : ℝ) (f : ℝ → ℝ) (a u : ℝ) :=
  -(t₀^2 + a^2)*u + 2*a*f a

private theorem reserve_step (ha : 0 ≤ a) (had : a < d)
    (hi : IntervalIntegrable f volume a d) (u v : ℝ)
    (hv : ∀ t, 0 ≤ t → t < d → secant f t d ≤ v) :
    (t₀^2 + a^2) * (v-u) + reserve t₀ f d v ≤
      reserve t₀ f a u + 2 * ∫ t in a..d, f t := by
  have he (x) (hx : x ∈ Icc a d) : f d + (x-d)*v ≤ f x := by
    rcases hx.2.eq_or_lt with e|e
    · subst x; simp
    have h := (div_le_iff₀ (sub_pos.mpr e)).mp (hv x (ha.trans hx.1) e)
    linarith only [h]
  have hj : IntervalIntegrable (fun x => x-d) volume a d :=
    (continuous_id.sub continuous_const).intervalIntegrable _ _
  have hm := intervalIntegral.integral_mono_on (f := fun x => f d + (x-d)*v)
    had.le (intervalIntegrable_const.add (hj.mul_const v)) hi he
  rw [intervalIntegral.integral_add intervalIntegrable_const (hj.mul_const v),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_sub (f := fun x => x)
      (continuous_id.intervalIntegrable a d) intervalIntegrable_const,
    integral_id, intervalIntegral.integral_const, intervalIntegral.integral_const,
    smul_eq_mul,smul_eq_mul] at hm
  have ha' := mul_le_mul_of_nonneg_left (he a (left_mem_Icc.mpr had.le)) ha
  unfold reserve
  linarith only [ha',hm]

private theorem relative_aux (hl : Mesh h a d l) (hg : Relative t₀ b l)
    (ha : 0 ≤ a) (hb : 0 < b) (hc : ConvexOn ℝ (Ici 0) f)
    (hd : AntitoneOn f (Ici 0)) (hm : Measurable f) {K : ℝ}
    (hf : ∀ t, f t ∈ Icc 0 K) {u : ℝ} (hu : u ≤ 0)
    (hs : ∀ t, a < t → u ≤ secant f a t) :
    8*b^2 * ((∫ t in a..d, f t) - rule f l) ≤
      reserve t₀ f a u + 2 * ∫ t in a..d, f t := by
  induction hl generalizing u with
  | nil x =>
    have he : 0 ≤ reserve t₀ f x u := add_nonneg
      (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) hu)
      (mul_nonneg (by positivity) (hf _).1)
    simpa [rule] using he
  | @cons x y z l hxy _ _ ih =>
    have hy := ha.trans_lt hxy
    obtain ⟨v,hv,hlow,hhigh⟩ := supporting hc hd hy
    have htail := ih (fun I hI => hg _ (List.mem_cons_of_mem _ hI)) hy.le hv hhigh
    let m := (x+y)/2
    have hxm : x < m := by unfold m; linarith
    have hmy : m < y := by unfold m; linarith
    have hw : (b*(y-x))^2 ≤ t₀^2 + x^2 := by
      have h₀ : b*(y-x) ≤ max t₀ x := hg (x,y) (by simp)
      refine (pow_le_pow_left₀ (mul_nonneg hb.le (sub_nonneg.mpr hxy.le)) h₀ 2).trans ?_
      rcases le_total t₀ x with h|h
      · rw [max_eq_right h]; exact le_add_of_nonneg_left (sq_nonneg _)
      · rw [max_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg _)
    have h₁ := (cell_error hc hm hf ha hxy le_rfl).2
    have h₂ := hc.slope_mono_adjacent ha hy.le hxm hmy
    have h₃ := sub_le_sub (hlow m (ha.trans hxm.le) hmy) (hs m hxm)
    have h₄ := mul_le_mul hw h₃ (sub_nonneg.mpr h₂) (by positivity)
    have h₅ := reserve_step (t₀ := t₀) ha hxy (interval_ok hm hf x y) u v hlow
    rw [rule,← intervalIntegral.integral_add_adjacent_intervals
      (interval_ok hm hf x y) (interval_ok hm hf y z)]
    unfold m at h₄
    linarith only [htail,h₄,h₅,mul_le_mul_of_nonneg_left h₁ (sq_nonneg b)]


theorem relative_midpoint (hl : Mesh h 0 d l) (hg : Relative t₀ b l)
    (hd : 0 ≤ d) (hb : 0 < b) (hc : ConvexOn ℝ (Ici 0) f)
    (hm : Measurable f) {K : ℝ} (hf : ∀ t, f t ∈ Icc 0 K)
    (ha : AntitoneOn f (Ici 0)) {L : ℝ} (hL : 0 ≤ L)
    (hs : ∀ t, 0 < t → f 0 - L*t ≤ f t) :
    8*b^2 * ((∫ t in Ioo 0 d, f t) - (∫ t, f t ∂nodes l)) ≤
      t₀^2 * L + 2 * ∫ t in Ioo 0 d, f t := by
  have he (t) (ht : 0 < t) : -L ≤ secant f 0 t := by
    rw [secant,sub_zero,le_div_iff₀ ht]; linarith only [hs t ht]
  have hw := relative_aux hl hg le_rfl hb hc ha hm hf (neg_nonpos.mpr hL) he
  rw [rule_integral hl hm hf,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hd]
  simpa [reserve] using hw

end RsaFormal.ForceFront.Late
