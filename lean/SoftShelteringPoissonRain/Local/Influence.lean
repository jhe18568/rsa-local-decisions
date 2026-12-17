import SoftShelteringPoissonRain.Local.Residual

/-! # Local differential estimate for the corrected log weight -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Local
open Window

variable {S : Scene}

variable {E h s B : ℝ} (c : Clock S.T h) {Y : State} {x p : Pose}

theorem sign_le {r z : ℝ} (hr : |r| = 1) : r*z ≤ |z| :=
  (le_abs_self _).trans_eq (by rw [abs_mul,hr,one_mul])

private theorem argument_drop (s) (Y : State) (x p : Pose) :
    argument c s (insert x Y) p - argument c s Y p =
      inc (corrected c s) (insert p Y) x - inc (corrected c s) Y x -
        shift c s * common S Y x p + primitive c s * joint S Y x p := by
  rw [argument_eq,argument_eq,common_eq,joint]
  unfold inc
  rw [Finset.insert_comm x p]
  ring

private theorem rho_change (hs : interiorTime c s) (hE : Ceiling S E) (hk : E*h ≤ 1/4)
    (hb : B ≤ E*h/2) (htrial : Trial c s B)
    (hy : Legal S Y) (hx : x ∈ free S Y) (hp : p ∈ free S (insert x Y))
    {r : ℝ} (hr : |r| = 1) :
    r * (rho c s (insert x Y) p - rho c s Y p) ≤
      4/3 * (B - r * inc (corrected c s) Y x) +
        (4/3 * (17/16*(E*h)) * (h/2)) * common S Y x p +
        (4/3 * (h^2/8)) * joint S Y x p := by
  have hp' := free_subset S Y x hp
  have hx' : x ∈ free S (insert p Y) := by
    rw [free_add] at hp ⊢
    exact ⟨hx,fun h => hp.2 (sym S h)⟩
  have ha := (argument_bound c hs hE hk hb htrial hy hp').1
  have ha' := (argument_bound c hs hE hk hb htrial (hy.ins hx) hp).1
  obtain ⟨m,hm,hmu,hm1,he⟩ := exp_between (by linarith only [hk]) ha ha'
  have h₁ := (sign_le hr).trans (htrial Y hy x hx)
  have h₂ := (sign_le hr).trans (htrial _ (hy.ins hp') x hx')
  have hA : m * (r * inc (corrected c s) (insert p Y) x - r * inc (corrected c s) Y x)
      ≤ 4/3 * (B - r * inc (corrected c s) Y x) := by
    exact (mul_le_mul_of_nonneg_left (sub_le_sub h₂ le_rfl) hm).trans
      (mul_le_mul_of_nonneg_right hmu (sub_nonneg.mpr h₁))
  have hB : r * ((1-m) * shift c s) * common S Y x p ≤
      4/3 * (17/16*(E*h)) * (h/2) * common S Y x p := by
    apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
    apply (sign_le hr).trans
    rw [abs_mul]
    exact mul_le_mul hm1 (c.shift _ hs.mem) (abs_nonneg _) ((abs_nonneg _).trans hm1)
  have hC : r * (m * primitive c s) * joint S Y x p ≤
      4/3 * (h^2/8) * joint S Y x p := by
    have hd := primitive_mem c (Ioo_subset_Icc_self hs.1)
    apply mul_le_mul_of_nonneg_right _ (joint_point hE Y x p).1
    apply (sign_le hr).trans
    rw [abs_of_nonneg (mul_nonneg hm hd.1)]
    exact mul_le_mul hmu hd.2 hd.1 (by norm_num)
  have hid : rho c s (insert x Y) p - rho c s Y p =
      m * (inc (corrected c s) (insert p Y) x - inc (corrected c s) Y x) +
      (1-m) * shift c s * common S Y x p + m * primitive c s * joint S Y x p := by
    rw [argument_drop] at he
    rw [common_eq] at he ⊢
    unfold rho rateAt
    linarith only [he]
  rw [hid]
  linarith only [hA,hB,hC]

theorem influence (hs : interiorTime c s) (hE : Ceiling S E) (hk : E*h ≤ 1/4)
    (hb : B ≤ E*h/2) (htrial : Trial c s B)
    (hy : Legal S Y) (hx : x ∈ free S Y) {r : ℝ} (hr : |r| = 1) :
    r * inc (resid c s) Y x ≤
      (4/3*total S) * (B - r * inc (corrected c s) Y x) + E * (B + 5/2*(E*h)^2) := by
  let H := free S (insert x Y)
  let M := 4/3 * (B - r * inc (corrected c s) Y x)
  let U := 4/3 * (17/16*(E*h)) * (h/2)
  let V := 4/3 * (h^2/8)
  have hm : 0 ≤ M := mul_nonneg (by norm_num)
    (sub_nonneg.mpr ((sign_le hr).trans (htrial _ hy x hx)))
  have hh : 0 ≤ h := by linarith only [(abs_nonneg _).trans (c.shift _ hs.mem)]
  have hu : 0 ≤ U := by unfold U; have := hE.1; positivity
  have hv : 0 ≤ V := by unfold V; positivity
  have hm' : 0 ≤ B := (abs_nonneg _).trans (htrial _ hy x hx)
  have hi := rho_int c hs Y
  have hi' := rho_int c hs (insert x Y)
  have hd : IntegrableOn (fun p => rho c s (insert x Y) p - rho c s Y p) H S.window.μ :=
    hi'.sub (hi.mono_set (free_subset S Y x))
  have h₁ :
      r * (∫ p in H, rho c s (insert x Y) p - rho c s Y p ∂S.window.μ) ≤
        total S * M + U * E^2 + V * (4*E^3) := by
    have hci := ((common_env S Y x).integrable S).const_mul U
    have hji := (joint_int S Y x).const_mul V
    have h₀ : IntegrableOn (fun p => M + U * common S Y x p) H S.window.μ :=
      (integrable_const _).add hci.integrableOn
    have he := setIntegral_mono_on (hd.const_mul r)
      (g := fun p => M + U * common S Y x p + V * joint S Y x p)
      (h₀.add hji.integrableOn) (free_meas S (insert x Y))
      (fun _ hp => rho_change c hs hE hk hb htrial hy hx hp hr)
    rw [integral_const_mul,integral_add h₀ hji.integrableOn,
      integral_add (integrable_const _) hci.integrableOn,integral_const_mul U,
      integral_const_mul V,setIntegral_const M,smul_eq_mul] at he
    exact he.trans (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right (measureReal_mono (μ := S.window.μ) (subset_univ H)) hm)
      (mul_le_mul_of_nonneg_left (((common_env S Y x).le_mass S H).trans
        (common_mass hE Y hx.1)) hu)) (mul_le_mul_of_nonneg_left (joint_mass hE Y hx.1 H) hv))
  have h₂ : -(r * ∫ p in removed S Y x, rho c s Y p ∂S.window.μ) ≤ E * (B + 9/8*(E*h)^2) := by
    have hpos : 0 ≤ B + 9/8*(E*h)^2 := by positivity
    have hb' := int_set_bound (μ := S.window.μ) (removed_meas S Y x)
      (fun p hp => (argument_bound c hs hE hk hb htrial hy hp.1).2)
    refine (neg_le_abs _).trans ?_
    rw [abs_mul,hr,one_mul]
    exact hb'.trans ((mul_le_mul_of_nonneg_left (degree_le S hE Y hx.1) hpos).trans_eq (mul_comm _ _))
  rw [integral_sub hi' (hi.mono_set (free_subset S Y x))] at h₁
  rw [inc,resid,resid,split_free S Y x hi]
  unfold M U V at h₁
  linarith only [h₁,h₂]

end RsaFormal.ForceFront.Local
