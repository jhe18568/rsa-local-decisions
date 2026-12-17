import SoftShelteringPoissonRain.Local.Pairs

/-! # Ordinary and newly-blocked-volume jump operators on measurable readouts -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Local
open Window

variable {S : Scene}

variable {f g : Test} {C : ℝ} {D : Set Pose}

theorem abs_int_le {v w : Pose → ℝ} (hm : MeasurableSet D) (hi : IntegrableOn w D S.window.μ)
    (he : ∀ p ∈ D, |v p| ≤ w p) :
    |∫ p in D, v p ∂S.window.μ| ≤ ∫ p in D, w p ∂S.window.μ := by
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hi
    ((ae_restrict_mem hm).mono fun p hp => (Real.norm_eq_abs _).trans_le (he _ hp))

theorem inc_int (S : Scene) (hf : Regular f) (Y) : Integrable (inc f Y) S.window.μ :=
  int_abs (hf.1.delta Y) (hf.2.choose_spec.diff Y)

theorem inc_mul_int {v : Pose → ℝ} (S : Scene) (hv : Measurable v) {B : ℝ}
    (hb : ∀ p, |v p| ≤ B) (hf : Regular f) (Y) :
    Integrable (fun p => v p * inc f Y p) S.window.μ :=
  (inc_int S hf Y).bdd_mul hv.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => (Real.norm_eq_abs _).trans_le (hb p))

/-- Control of one Euler step by a convex combination on the successor
states. Only the bounds on g on the support of v are needed. -/
theorem convex_step {u : ℝ} {v g : Pose → ℝ} {z : ℝ}
    (hm : MeasurableSet D) (hi : IntegrableOn v D S.window.μ)
    (hn : ∀ p, 0 ≤ v p) (hu : 0 ≤ u) (hr : u * (∫ p in D, v p ∂S.window.μ) ≤ 1)
    (hz : |z| ≤ C) (hg : ∀ p ∈ D, |g p| ≤ C)
    (hgi : IntegrableOn (fun p => v p * g p) D S.window.μ) :
    |z + u * (∫ p in D, v p * (g p - z) ∂S.window.μ)| ≤ C := by
  let m := ∫ p in D, v p ∂S.window.μ
  have he : (∫ p in D, v p * (g p - z) ∂S.window.μ) =
      (∫ p in D, v p * g p ∂S.window.μ) - m * z := by
    simp_rw [mul_sub]
    rw [integral_sub hgi (hi.mul_const _), integral_mul_const]
  have he' : |∫ p in D, v p * g p ∂S.window.μ| ≤ m * C := by
    have hb := hi.mul_const C
    rw [show m * C = ∫ p in D, v p * C ∂S.window.μ from (integral_mul_const _ _).symm]
    apply abs_int_le hm hb
    intro p hp
    rw [abs_mul,abs_of_nonneg (hn p)]
    exact mul_le_mul_of_nonneg_left (hg p hp) (hn p)
  rw [he,show z + u * ((∫ p in D, v p * g p ∂S.window.μ) - m*z) =
    (1-u*m)*z + u*(∫ p in D, v p * g p ∂S.window.μ) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg (sub_nonneg.mpr hr)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hr))
    (mul_le_mul_of_nonneg_left he' hu)).trans_eq (by unfold m; ring)

inductive Kind where
  | plain
  | weighted

namespace Kind

def coeff (j : Kind) (S : Scene) (Y : State) : Pose → ℝ :=
  match j with
  | plain => fun _ => 1
  | weighted => degree S Y

def scale (S : Scene) := (1 + total S) * total S

theorem scale_nn (S : Scene) : 0 ≤ scale S :=
  mul_nonneg (add_nonneg zero_le_one (total_nn S)) (total_nn S)

variable (j : Kind)

theorem coeff_env (S : Scene) (Y) : Envelope (j.coeff S Y) := by
  cases j
  · exact Envelope.const zero_le_one
  · exact degree_env _ _

theorem coeff_bound (S : Scene) (Y p) : |j.coeff S Y p| ≤ 1 + total S := by
  rw [abs_of_nonneg ((j.coeff_env S Y).nonneg p)]
  cases j
  · exact le_add_of_nonneg_right (total_nn S)
  · exact (degree_total S Y p).trans (le_add_of_nonneg_left zero_le_one)

theorem coeff_joint (S : Scene) : Measurable (fun z : CloudP × Pose => j.coeff S (cfg z.1) z.2) := by
  cases j
  · exact measurable_const
  · exact degree_joint S

theorem coeff_mass (S : Scene) (Y) (D : Set Pose) (hm : MeasurableSet D) :
    (∫ p in D, j.coeff S Y p ∂S.window.μ) ≤ scale S := by
  refine (set_upper hm ((j.coeff_env S Y).integrable S).integrableOn (C := 1+total S)
    (fun p _ => (le_abs_self _).trans (j.coeff_bound _ _ _))).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ D)) (add_nonneg zero_le_one (total_nn S))

theorem coeff_inc (S : Scene) (hf : Regular f) (X Y) :
    Integrable (fun p => j.coeff S X p * inc f Y p) S.window.μ :=
  inc_mul_int S (j.coeff_env S X).1 (j.coeff_bound S X) hf Y

def act (S : Scene) (f : Test) (Y : State) :=
  ∫ p in free S Y, j.coeff S Y p * inc f Y p ∂S.window.μ

def step (S : Scene) (u : ℝ) (f : Test) (Y : State) :=
  f Y + u * j.act S f Y

def steps (S : Scene) (u : ℝ) (n : ℕ) (f : Test) := (j.step S u)^[n] f

theorem act_meas (S : Scene) (hf : Reads f) : Reads (j.act S f) := by
  have hm : Measurable (fun z : CloudP × Pose => j.coeff S (cfg z.1) z.2 *
      inc f (cfg z.1) z.2) :=
    (j.coeff_joint S).mul (hf.add_one.sub (Measurable.comp (g := fun a => f (cfg a)) hf measurable_fst))
  have hi := hm.indicator (free_joint S)
  have he (a : CloudP) : j.act S f (cfg a) =
      ∫ p, {z : CloudP × Pose | z.2 ∈ free S (cfg z.1)}.indicator
        (fun z => j.coeff S (cfg z.1) z.2 * inc f (cfg z.1) z.2) (a,p) ∂S.window.μ :=
    (integral_indicator (free_meas S (cfg a))).symm
  unfold Reads
  simp_rw [he]
  exact hi.stronglyMeasurable.integral_prod_right'.measurable

theorem act_bound (S : Scene) (hb : Bdd f C) : Bdd (j.act S f) (2 * scale S * C) := by
  intro Y
  have hw := j.coeff_env S Y
  have he : |j.act S f Y| ≤ ∫ p in free S Y, j.coeff S Y p * (2*C) ∂S.window.μ := by
    apply abs_int_le (free_meas S Y) (((hw.integrable S).mul_const _).integrableOn)
    intro p _
    rw [abs_mul,abs_of_nonneg (hw.nonneg p)]
    exact mul_le_mul_of_nonneg_left (hb.diff Y p) (hw.nonneg p)
  rw [integral_mul_const] at he
  exact he.trans ((mul_le_mul_of_nonneg_right (j.coeff_mass S Y _ (free_meas S Y))
    (mul_nonneg (by norm_num) hb.nonneg)).trans_eq (by ring))

theorem act_reg (S : Scene) (hf : Regular f) : Regular (j.act S f) :=
  ⟨j.act_meas S hf.1,_,j.act_bound S hf.2.choose_spec⟩

theorem step_reg (S : Scene) (u) (hf : Regular f) : Regular (j.step S u f) :=
  hf.add ((j.act_reg S hf).scale u)

theorem steps_succ (S : Scene) (u) (n : ℕ) (f : Test) :
    j.steps S u (n+1) f = j.step S u (j.steps S u n f) := Function.iterate_succ_apply' _ _ _

theorem steps_reg (S : Scene) (u) (hf : Regular f) (n) : Regular (j.steps S u n f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [steps_succ]; exact j.step_reg S u ih

theorem act_add (S : Scene) (hf : Regular f) (hg : Regular g) :
    j.act S (fun Y => f Y + g Y) = fun Y => j.act S f Y + j.act S g Y := by
  funext Y
  rw [act,act,act, ← integral_add (j.coeff_inc S hf Y Y).integrableOn
    (j.coeff_inc S hg Y Y).integrableOn]
  apply integral_congr_ae
  filter_upwards with p
  unfold inc
  ring

theorem act_mul (S : Scene) (a : ℝ) (f : Test) :
    j.act S (fun Y => a * f Y) = fun Y => a * j.act S f Y := by
  funext Y
  rw [act,act,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  unfold inc
  ring

theorem act_sub (S : Scene) (hf : Regular f) (hg : Regular g) :
    j.act S (fun Y => f Y - g Y) = fun Y => j.act S f Y - j.act S g Y := by
  simpa only [neg_one_mul,sub_eq_add_neg] using (j.act_add S hf (hg.scale (-1))).trans
    (congrArg (fun a => fun Y => j.act S f Y + a Y) (j.act_mul S (-1) g))

theorem step_sub (S : Scene) (u : ℝ) (hf : Regular f) (hg : Regular g) :
    j.step S u (fun Y => f Y - g Y) = fun Y => j.step S u f Y - j.step S u g Y := by
  funext Y
  rw [step,step,step,j.act_sub S hf hg]
  ring

theorem act_step (S : Scene) (u : ℝ) (hf : Regular f) :
    j.act S (j.step S u f) = j.step S u (j.act S f) := by
  change j.act S (fun Y => f Y + u * j.act S f Y) = _
  rw [j.act_add S hf ((j.act_reg S hf).scale _),j.act_mul]
  rfl

def Safe (S : Scene) (u : ℝ) := 0 ≤ u ∧ u * scale S ≤ 1

theorem step_at {u} (hu : Safe S u) (hf : Regular f) {Y}
    (hz : |f Y| ≤ C) (hg : ∀ p ∈ free S Y, |f (insert p Y)| ≤ C) :
    |j.step S u f Y| ≤ C := by
  have hw := j.coeff_env S Y
  have hgi : Integrable (fun p => j.coeff S Y p * f (insert p Y)) S.window.μ :=
    (hw.integrable S).mul_bdd (hf.1.insert_at Y).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => (Real.norm_eq_abs _).trans_le (hf.2.choose_spec _))
  exact convex_step (free_meas S Y) (hw.integrable S).integrableOn hw.nonneg hu.1
    ((mul_le_mul_of_nonneg_left (j.coeff_mass S Y _ (free_meas S Y)) hu.1).trans hu.2)
    hz hg hgi.integrableOn

theorem steps_bound {u} (hu : Safe S u) (hf : Regular f) (hb : Bdd f C) (n) :
    Bdd (j.steps S u n f) C := by
  induction n with
  | zero => exact hb
  | succ n ih =>
    rw [steps_succ]
    exact fun _ => j.step_at hu (j.steps_reg S u hf n) (ih _) (fun _ _ => ih _)

end Kind
end RsaFormal.ForceFront.Local
