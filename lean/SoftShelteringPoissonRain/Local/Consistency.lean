import SoftShelteringPoissonRain.Local.Product

/-! # The normalised generator error on the finite comparison path -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Local
open Window

variable {S : Scene}

open Kind

variable {E h s C : ℝ} {n : ℕ} {f g : Test} {w : Pose → ℝ}
    (c : Clock S.T h)

/-- We use this comparison for the given clock and for the original
continuous clock (zero mesh size). -/
def Regime (E : ℝ) := Small S.T E h ∨ (h = 0 ∧ c.slot = id)

theorem Regime.nonneg {c : Clock S.T h} (hh : Regime c E) : 0 ≤ h :=
  hh.elim (fun h => h.1.le) (fun h => h.1.ge)

theorem Regime.small {c : Clock S.T h} (hh : Regime c E) : E*h ≤ 1/4 :=
  hh.elim (fun h => h.2.1) (fun h => by rw [h.1]; norm_num)

theorem rho_cap (hE : Ceiling S E) (hh : Regime c E)
    (hs : interiorTime c s) {Y} (hy : Legal S Y) {p} (hp : p ∈ free S Y) :
    |rho c s Y p| ≤ 5/2 * (E*h)^2 * Real.exp (E*s) := by
  rcases hh with hh|⟨hz,hi⟩
  · exact (rate_estimate c hE hh hs hy hp).2
  have he : rateAt c s Y p = rateAt (S := S) (original S.T) s Y p := by
    unfold rateAt argument shift inc logZ raw back
    rw [hi]
    rfl
  rw [rho,he,original_rate S _ (Ioo_subset_Icc_self hs.1)]
  simp [shift,hz,hi]

def tilted (s : ℝ) (f : Test) (Y : State) :=
  ∫ p in free S Y, rateAt c s Y p * inc f Y p ∂S.window.μ

theorem tilted_int (hf : Regular f) (hs : interiorTime c s) (Y : State) :
    IntegrableOn (fun p => rateAt c s Y p * inc f Y p) (free S Y) S.window.μ :=
  (rate_int c Y hs).mul_bdd (hf.1.delta Y).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => (Real.norm_eq_abs _).trans_le (hf.2.choose_spec.diff Y p))

theorem tilted_sub (hf : Regular f) (hg : Regular g) (hs : interiorTime c s) (Y : State) :
    tilted c s (fun X => f X - g X) Y = tilted c s f Y - tilted c s g Y := by
  unfold tilted
  rw [← integral_sub (tilted_int c hf hs Y) (tilted_int c hg hs Y)]
  apply integral_congr_ae
  filter_upwards with p
  unfold inc
  ring

theorem tilted_upper (hf : Regular f) (hs : interiorTime c s) {Y : State} (hy : Legal S Y)
    {B r : ℝ} (hr : |r| = 1) (hb : ∀ X, Legal S X → |f X| ≤ B) :
    r * tilted c s f Y ≤ total S * rough S * (B - r * f Y) := by
  have hd := (sign_le hr).trans (hb Y hy)
  rw [mul_assoc]
  apply row_upper (free_meas S Y) (tilted_int c hf hs Y)
    (mul_nonneg (rough_pos S).le (sub_nonneg.mpr hd))
  intro p hp
  rw [inc,mul_left_comm,mul_sub]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub ((sign_le hr).trans (hb _ (hy.ins hp))) le_rfl)
    (rate_pos c _ _ _).le).trans (mul_le_mul_of_nonneg_right (rate_rough c Y p hs) (sub_nonneg.mpr hd))

theorem tilted_diff (hE : Ceiling S E) (hh : Regime c E) (hf : Regular f)
    (hw : Envelope w) (hc : Controls S w f) (hs : interiorTime c s)
    {Y} (hy : Legal S Y) :
    |tilted c s f Y - (plain.act S f Y + shift c s * weighted.act S f Y)| ≤
      5/2 * (E*h)^2 * Real.exp (E*s) * mass S w := by
  let d := 5/2 * (E*h)^2 * Real.exp (E*s)
  have he : 0 ≤ d := by unfold d; positivity
  rw [tilted,act,act, ← integral_const_mul,
    ← integral_add (plain.coeff_inc S hf Y Y).integrableOn
      ((weighted.coeff_inc S hf Y Y).const_mul _).integrableOn,
    ← integral_sub (g := fun p => plain.coeff S Y p * inc f Y p +
      shift c s * (weighted.coeff S Y p * inc f Y p)) (tilted_int c hf hs Y)
      ((plain.coeff_inc S hf Y Y).integrableOn.add
        ((weighted.coeff_inc S hf Y Y).const_mul _).integrableOn)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw.le_mass S (free S Y)) he)
  rw [← integral_const_mul]
  apply abs_int_le (free_meas S _) (((hw.integrable S).const_mul d).integrableOn)
  intro p hp
  simp only [coeff,one_mul]
  rw [show rateAt c s Y p * inc f Y p - (inc f Y p + shift c s * (degree S Y p * inc f Y p)) =
      rho c s Y p * inc f Y p by unfold rho; ring,abs_mul]
  exact mul_le_mul (rho_cap c hE hh hs hy hp) (hc _ hy _ hp) (abs_nonneg _) he

def source (S : Scene) (E h s : ℝ) (w : Pose → ℝ) :=
  3 * (E*h)^2 * Real.exp (2*E*s) * mass S w

private theorem scalar_cost {r k z m : ℝ} (hr : 0 ≤ r) (hk : 0 ≤ k) (hk' : k ≤ 1/4)
    (hz : 1 ≤ z) (hm : 0 ≤ m) (hsmall : r ≤ k^2/4) :
    (r + 5/2 * k^2 * z) * (Real.exp r * (z*m)) ≤ 3 * k^2 * z^2 * m := by
  have h0 := pow_le_pow_left₀ hk hk' 2
  have h1 : r ≤ 1/64 := by linarith only [hsmall,h0]
  have he : Real.exp r ≤ 12/11 :=
    (Real.exp_bound_div_one_sub_of_interval hr (by linarith only [h1])).trans
      ((div_le_iff₀ (by linarith only [h1] : 0 < 1-r)).mpr (by linarith only [h1]))
  have h2 : r + 5/2 * k^2 * z ≤ 11/4 * k^2 * z :=
    by linarith only [hsmall,mul_le_mul_of_nonneg_left hz (sq_nonneg k)]
  have hz0 : 0 ≤ z := zero_le_one.trans hz
  refine (mul_le_mul h2 (mul_le_mul_of_nonneg_right he (mul_nonneg hz0 hm))
    (by positivity) (by positivity)).trans_eq ?_
  ring

theorem path_defect (hE : Ceiling S E) (hh : Regime c E) (hf : Regular f)
    (hb : Bdd f C) (hw : Envelope w) (hc : Controls S w f) (hN : Fine S h n)
    (hs : interiorTime c s) {Y : State} (hy : Legal S Y) :
    |velocity c n f s Y - tilted c s (path c n f s) Y| ≤
      remCost S h C n + source S E h s w := by
  have h₁ := product_error c hE hf hb hw hc hN hs hy
  obtain ⟨v,hv,hc',hm⟩ := path_env c hE hf hw hc hN (Ioo_subset_Icc_self hs.1)
  have h₂ := tilted_diff c hE hh (path_regular c hf n s) hv hc' hs hy
  rw [abs_sub_comm] at h₂
  have hcst := h₂.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ hcst).trans ?_)
  rw [add_assoc,← add_mul]
  apply add_le_add le_rfl
  have hR := primitive_mem c (Ioo_subset_Icc_self hs.1)
  unfold amplitude source
  rw [show 2*E*s = s*E + s*E by ring,Real.exp_add,← sq, mul_comm E s]
  refine scalar_cost (mul_nonneg hR.1 (by positivity)) (mul_nonneg hE.1.le hh.nonneg) hh.small
    (Real.one_le_exp_iff.mpr (mul_nonneg hs.1.1.le hE.1.le)) (mass_nn S hw) ?_
  exact (mul_le_mul_of_nonneg_right hR.2 (by positivity : 0 ≤ 2*E^2)).trans_eq (by ring)

end RsaFormal.ForceFront.Local
