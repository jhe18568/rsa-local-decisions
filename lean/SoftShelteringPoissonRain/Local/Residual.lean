import SoftShelteringPoissonRain.Local.Pairs
import SoftShelteringPoissonRain.Local.Coarse

/-! # Removing the first-order clock displacement from log mass -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Local

variable {S : Scene} {h E s k : ℝ} (c : Clock S.T h)

/-- Pointwise exponential estimates in the bootstrap range. -/
theorem exp_small {x : ℝ} (hx : |x| ≤ 17/64) :
    |Real.exp x - 1 - x| ≤ (2/3)*x^2 ∧ Real.exp x ≤ 4/3 ∧
      |Real.exp x - 1| ≤ (4/3)*|x| := by
  have h := Real.exp_bound (n := 3) (hx.trans (by norm_num)) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial, pow_succ] at h
  have he := Real.add_one_le_exp x
  have hsq := sq_nonneg x
  have h3 : |x| ^ 3 ≤ (17/64) * x ^ 2 := by
    rw [pow_succ, sq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right hx hsq
  rw [pow_succ,sq_abs] at h3
  have hu : Real.exp x - 1 - x ≤ 2/3*x^2 := by
    linarith only [(abs_le.mp h).2,h3,hsq]
  have hn : -(2/3*x^2) ≤ Real.exp x - 1 - x := by linarith only [he,hsq]
  have h2 := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at h2
  have hs := mul_le_mul_of_nonneg_left hx (abs_nonneg x)
  rw [← sq,sq_abs] at hs
  exact ⟨abs_le.mpr ⟨hn,hu⟩,by linarith only [hu,h2,(abs_le.mp hx).2],
    abs_le.mpr ⟨by linarith only [he,neg_le_abs x,abs_nonneg x],
      by linarith only [hu,hs,le_abs_self x,abs_nonneg x]⟩⟩

/-- A secant slope, used only pointwise. It need not be selected measurably. -/
theorem exp_between {x y : ℝ} {A : ℝ} (ha : A ≤ 17/64) (hx : |x| ≤ A) (hy : |y| ≤ A) :
    ∃ m, 0 ≤ m ∧ m ≤ 4/3 ∧ |1-m| ≤ 4/3*A ∧ Real.exp y - Real.exp x = m*(y-x) := by
  have aux {u v : ℝ} (hu : |u| ≤ A) (hv : |v| ≤ A) (h : u < v) :
      ∃ m, 0 ≤ m ∧ m ≤ 4/3 ∧ |1-m| ≤ 4/3*A ∧ Real.exp v - Real.exp u = m*(v-u) := by
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp h
      Real.continuous_exp.continuousOn (fun z _ => Real.hasDerivAt_exp z)
    have h' := abs_le.mpr ⟨(abs_le.mp hu).1.trans hz.1.le,hz.2.le.trans (abs_le.mp hv).2⟩
    have hb := (exp_small (h'.trans ha)).2
    refine ⟨Real.exp z,(Real.exp_pos _).le,hb.1,?_,((eq_div_iff (sub_pos.mpr h).ne').mp he).symm⟩
    rw [abs_sub_comm]
    exact hb.2.trans (mul_le_mul_of_nonneg_left h' (by norm_num))
  rcases lt_trichotomy x y with h|rfl|h
  · exact aux hx hy h
  · refine ⟨1,zero_le_one,by norm_num,?_,by ring⟩
    simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 4/3) ((abs_nonneg _).trans hx)
  · obtain ⟨m,hm,h₁,h₂,he⟩ := aux hy hx h
    exact ⟨m,hm,h₁,h₂,by linarith only [he]⟩

def corrected (s : ℝ) (Y : State) := logZ c s Y - primitive c s * pairs S Y
def rho (s : ℝ) (Y : State) (p : Pose) := rateAt c s Y p - 1 - shift c s * degree S Y p
def resid (s : ℝ) (Y : State) := ∫ p in free S Y, rho c s Y p ∂S.window.μ

theorem corrected_cont (Y : State) :
    ContinuousOn (fun r => corrected c r Y) (Icc 0 S.T) :=
  (logZ_cont c Y).sub ((primitive_cont c).mul continuousOn_const)

theorem corrected_start (Y : State) : corrected c 0 Y = 0 := by
  rw [corrected,logZ_start,primitive,timeLeft,sub_zero,c.finish,zero_mul,sub_zero]

theorem rho_meas (s Y) : Measurable (rho c s Y) :=
  ((rate_meas c s Y).sub measurable_const).sub (measurable_const.mul (degree_meas _ _))

theorem rho_int (hs : interiorTime c s) (Y) :
    IntegrableOn (rho c s Y) (free S Y) S.window.μ :=
  ((rate_int c Y hs).sub (integrable_const 1)).sub
    (((degree_env S Y).integrable S).const_mul _).integrableOn

theorem corrected_deriv (hs : interiorTime c s) (Y) :
    HasDerivAt (fun r => corrected c r Y) (resid c s Y) s := by
  have he : resid c s Y = (∫ p in free S Y, rateAt c s Y p - 1 ∂S.window.μ) -
      shift c s * pairs S Y := by
    rw [resid,pairs, ← integral_const_mul,
      ← integral_sub (show IntegrableOn (fun p => rateAt c s Y p - 1) (free S Y) S.window.μ
        from (rate_int c Y hs).sub (integrable_const 1))
        (((degree_env S Y).integrable S).const_mul _).integrableOn]
    rfl
  rw [he]
  exact (logZ_deriv c Y hs).sub ((primitive_deriv c hs).mul_const _)

theorem corrected_bdd (hs : s ∈ Icc 0 S.T) :
    Bdd (corrected c s) (logCap S + (h^2/8)*total S^2) := by
  intro Y
  rw [corrected]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (primitive_mem c hs).1]
  exact add_le_add (logZ_bound c hs Y) (mul_le_mul (primitive_mem c hs).2
    (pairs_bdd S Y) (abs_nonneg _) (by positivity))

theorem resid_bdd (hs : interiorTime c s) :
    Bdd (resid c s) ((rough S + 1 + h/2 * total S) * total S) := by
  have hu := c.shift _ hs.mem
  have hh : 0 ≤ h/2 := (abs_nonneg _).trans hu
  have hb (Y : State) (p : Pose) : |rho c s Y p| ≤ rough S + 1 + h/2 * total S := by
    rw [rho]
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans ?_) ?_)
    · rw [abs_one, abs_of_pos (rate_pos _ _ _ _)]
      exact add_le_add (rate_rough c Y p hs) le_rfl
    · rw [abs_mul,abs_of_nonneg (degree_nn _ _ _)]
      exact mul_le_mul hu (degree_total S Y p) (degree_nn _ _ _) hh
  intro Y
  exact (int_set_bound (free_meas S Y) (fun p _ => hb Y p)).trans
    (mul_le_mul_of_nonneg_left (vol_bounds S Y).2
      ((abs_nonneg _).trans (hb Y default)))

theorem argument_eq (s Y p) :
    argument c s Y p = shift c s * degree S Y p - primitive c s * loss S Y p +
      inc (corrected c s) Y p := by
  unfold argument inc corrected loss
  ring

/-- Statewise trial bound. Only states reachable by legal insertions
participate. It is discharged by comparison, not assumed by the final result. -/
def Trial (s b : ℝ) :=
  ∀ Y, Legal S Y → ∀ x ∈ free S Y, |inc (corrected c s) Y x| ≤ b

theorem argument_bound (hs : interiorTime c s) (hE : Ceiling S E) (hk : E*h ≤ 1/4)
    {B : ℝ} (hb : B ≤ E*h/2) (htrial : Trial c s B)
    {Y} (hy : Legal S Y) {p} (hp : p ∈ free S Y) :
    |argument c s Y p| ≤ 17/16*(E*h) ∧
    |rho c s Y p| ≤ B + 9/8*(E*h)^2 := by
  have hc := c.shift _ hs.mem
  have hh : 0 ≤ h/2 := (abs_nonneg _).trans hc
  have hk0 : 0 ≤ E*h := mul_nonneg hE.1.le (by linarith only [hh])
  have h₀ := primitive_mem c (Ioo_subset_Icc_self hs.1)
  have hd : |shift c s * degree S Y p| ≤ E*h/2 := by
    rw [abs_mul,abs_of_nonneg (degree_nn _ _ _)]
    exact (mul_le_mul hc (degree_le S hE Y hp.1) (degree_nn _ _ _) hh).trans_eq (by ring)
  have he : |primitive c s * loss S Y p| ≤ (E*h)^2/4 := by
    have hl := loss_bounds hE Y hp.1
    rw [abs_mul,abs_of_nonneg h₀.1,abs_of_nonneg hl.1]
    exact (mul_le_mul h₀.2 hl.2 hl.1 (by positivity)).trans_eq (by ring)
  have hu := htrial _ hy _ hp
  have hl : |argument c s Y p| ≤ 17/16*(E*h) := by
    rw [argument_eq]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add hd he)) hu).trans ?_)
    linarith only [hb,mul_le_mul_of_nonneg_left hk hk0]
  have ha := (exp_small (hl.trans (by linarith only [hk]))).1
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs] at h2
  have hid : rho c s Y p = (Real.exp (argument c s Y p) - 1 - argument c s Y p) -
      primitive c s * loss S Y p + inc (corrected c s) Y p := by
    unfold rho rateAt
    linarith only [argument_eq c s Y p]
  refine ⟨hl,?_⟩
  rw [hid]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add ha he)) hu).trans ?_)
  linarith only [h2,sq_nonneg (E*h)]

end RsaFormal.ForceFront.Local
