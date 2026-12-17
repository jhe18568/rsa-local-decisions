import SoftShelteringPoissonRain.Local.Generator

/-! # Insertion differences of the two generators -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Local
open Window

variable {S : Scene}

variable {f : Test} {w : Pose → ℝ} {C E : ℝ}

def mixedInc (f : Test) (Y : State) (x p : Pose) := inc f (insert x Y) p - inc f Y p

theorem mixed_swap (f : Test) (Y : State) (x p : Pose) :
    mixedInc f Y x p = mixedInc f Y p x := by
  unfold mixedInc inc
  rw [Finset.insert_comm x p]
  ring

theorem mixed_bound (hf : Bdd f C) (Y x p) : |mixedInc f Y x p| ≤ 2*C + 2*C :=
  (abs_sub _ _).trans (add_le_add (hf.diff _ _) (hf.diff _ _))

theorem mixed_meas (hf : Reads f) (Y) :
    Measurable (fun z : Pose × Pose => mixedInc f Y z.1 z.2) := by
  have h : Measurable (fun z : Pose × Pose => f (insert z.2 (insert z.1 Y))) := by
    obtain ⟨a,rfl⟩ := cfg_exists Y
    have he := push_meas.comp (show Measurable (fun z : Pose × Pose => (z.1,a))
      from measurable_fst.prodMk measurable_const)
    have he' := hf.add_one.comp (he.prodMk measurable_snd)
    simp only [Function.comp_def,cfg_push] at he'
    exact he'
  exact (h.sub ((hf.insert_at Y).comp measurable_fst)).sub ((hf.delta Y).comp measurable_snd)

theorem common_weight (S : Scene) (hw : Envelope w) (Y x) (D : Set Pose) :
    (∫ p in D, common S Y x p * w p ∂S.window.μ) ≤ transport S (transport S w) x := by
  rw [show (∫ p in D, common S Y x p * w p ∂S.window.μ) =
    ∫ q in removed S Y x, ∫ p in D ∩ ban S q, w p ∂S.window.μ ∂S.window.μ from
      (double_hit S hw).symm]
  have hm : Measurable (fun q => ∫ p in D ∩ ban S q, w p ∂S.window.μ) := by
    have he (q) : (∫ p in D ∩ ban S q, w p ∂S.window.μ) =
        ∫ p in D, (ban S q).indicator w p ∂S.window.μ := by
      rw [inter_comm,← Measure.restrict_restrict (ban_meas S q),integral_indicator (ban_meas S q)]
    simp_rw [he]
    have h : Measurable (fun z : Pose × Pose => (ban S z.1).indicator w z.2) :=
      Measurable.ite (hit_comp S (u := Prod.snd) (v := Prod.fst) measurable_snd measurable_fst)
        (hw.1.comp measurable_snd) measurable_const
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have ht := transport_env S hw
  have hi : Integrable (fun q => ∫ p in D ∩ ban S q, w p ∂S.window.μ) S.window.μ :=
    Midpoint.bounded_integrable hm (K := mass S w)
      (fun q => ⟨integral_nonneg hw.nonneg,hw.le_mass S _⟩)
  exact (integral_mono (hi.integrableOn (s := removed S Y x)) (ht.integrable S).integrableOn
    (fun q => hw.restrict_le S inter_subset_right)).trans
      (ht.restrict_le S inter_subset_right)

namespace Kind
variable (j : Kind)

def surviving (S : Scene) (f : Test) (Y : State) (x : Pose) :=
  ∫ p in free S (insert x Y), j.coeff S Y p * mixedInc f Y x p ∂S.window.μ

def blocked (S : Scene) (f : Test) (Y : State) (x : Pose) :=
  ∫ p in removed S Y x, j.coeff S Y p * inc f Y p ∂S.window.μ

def changed (S : Scene) (f : Test) (Y : State) (x : Pose) :=
  ∫ p in free S (insert x Y), common S Y x p * inc f (insert x Y) p ∂S.window.μ

def correction (S : Scene) (f : Test) (Y : State) (x : Pose) :=
  match j with
  | plain => 0
  | weighted => changed S f Y x

theorem act_difference (S : Scene) (hf : Regular f) (Y x) :
    inc (j.act S f) Y x =
      j.surviving S f Y x - j.blocked S f Y x - j.correction S f Y x := by
  let X := insert x Y
  have hi := j.coeff_inc S hf Y Y
  have hj := j.coeff_inc S hf Y X
  have hk := j.coeff_inc S hf X X
  have hs : j.surviving S f Y x =
      (∫ p in free S X, j.coeff S Y p * inc f X p ∂S.window.μ) -
      ∫ p in free S X, j.coeff S Y p * inc f Y p ∂S.window.μ := by
    rw [← integral_sub hj.integrableOn hi.integrableOn,surviving]
    simp only [mixedInc,mul_sub,X]
  have hc : j.correction S f Y x =
      (∫ p in free S X, j.coeff S Y p * inc f X p ∂S.window.μ) -
      ∫ p in free S X, j.coeff S X p * inc f X p ∂S.window.μ := by
    rw [← integral_sub hj.integrableOn hk.integrableOn]
    cases j
    · simp [coeff,correction]
    · simp only [coeff,correction,changed,common_eq,sub_mul,X]
  rw [hs,hc,inc,act,act,split_free S Y x hi.integrableOn,blocked]
  unfold X
  ring

/-- Growth of the pointwise envelope, computed on the original Ω. -/
def grow (S : Scene) (E : ℝ) (w : Pose → ℝ) : Pose → ℝ :=
  match j with
  | plain => transport S w
  | weighted => fun x => E * transport S w x + transport S (transport S w) x

def speed (E : ℝ) : ℝ := match j with
  | plain => E
  | weighted => 2 * E^2

theorem speed_nn (he : 0 < E) : 0 ≤ j.speed E := by
  cases j <;> simp only [speed] <;> positivity

theorem grow_env (S : Scene) (he : 0 < E) (hw : Envelope w) : Envelope (j.grow S E w) := by
  have ht := transport_env S hw
  cases j
  · exact ht
  · exact (ht.smul he.le).add (transport_env S ht)

theorem grow_mass (hE : Ceiling S E) (hw : Envelope w) :
    mass S (j.grow S E w) ≤ j.speed E * mass S w := by
  cases j with
  | plain => exact transport_mass hE hw
  | weighted =>
    have ht := transport_env S hw
    have hi := (ht.integrable S).const_mul E
    have hu := mul_le_mul_of_nonneg_left (transport_mass hE hw) hE.1.le
    rw [mass,grow,integral_add hi ((transport_env S ht).integrable S),integral_const_mul]
    exact (add_le_add hu ((transport_mass hE ht).trans hu)).trans_eq (by rw [speed]; ring)

theorem perturbation (hE : Ceiling S E) (hw : Envelope w) (hc : Controls S w f)
    {Y} (hy : Legal S Y) {x} (hx : x ∈ free S Y) :
    |j.blocked S f Y x| + |j.correction S f Y x| ≤ j.grow S E w x := by
  have h₀ (p) (hp : p ∈ removed S Y x) := hc Y hy p hp.1
  have ht : (∫ p in removed S Y x, w p ∂S.window.μ) ≤ transport S w x :=
    hw.restrict_le S inter_subset_right
  cases j with
  | plain =>
    simp only [correction,abs_zero,add_zero,blocked,coeff,one_mul,grow]
    exact (abs_int_le (removed_meas S Y x) (hw.integrable S).integrableOn h₀).trans ht
  | weighted =>
    have h₁ : |weighted.blocked S f Y x| ≤ E * transport S w x := by
      apply le_trans (b := ∫ p in removed S Y x, E * w p ∂S.window.μ)
      · rw [blocked]
        apply abs_int_le (removed_meas S Y x) (((hw.integrable S).const_mul E).integrableOn)
        intro p hp
        rw [coeff,abs_mul,abs_of_nonneg (degree_nn _ _ _)]
        exact mul_le_mul (degree_le S hE Y hp.1.1) (h₀ p hp) (abs_nonneg _) hE.1.le
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left ht hE.1.le
    refine add_le_add h₁ (le_trans ?_ (common_weight S hw Y x (free S (insert x Y))))
    rw [correction,changed]
    apply abs_int_le (free_meas S _) (((common_env S Y x).mul hw).integrable S).integrableOn
    intro p hp
    rw [abs_mul,abs_of_nonneg ((common_env S Y x).nonneg _)]
    exact mul_le_mul_of_nonneg_left (hc _ (hy.ins hx) p hp) ((common_env S Y x).nonneg p)

theorem transport_step {u} (hu : Safe S u) (hf : Regular f)
    (hc : Controls S w f) {Y} (hy : Legal S Y) {x} (hx : x ∈ free S Y) :
    |inc f Y x + u * j.surviving S f Y x| ≤ w x := by
  let g (p) := inc f (insert p Y) x
  have hw := j.coeff_env S Y
  have hm : Measurable g := by
    have he : g = fun p => f (insert p (insert x Y)) - f (insert p Y) := by
      funext p
      unfold g inc
      rw [Finset.insert_comm]
    rw [he]
    exact (hf.1.insert_at _).sub (hf.1.insert_at _)
  have hi : Integrable (fun p => j.coeff S Y p * g p) S.window.μ :=
    (hw.integrable S).mul_bdd hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => (Real.norm_eq_abs _).trans_le
        (hf.2.choose_spec.diff (insert p Y) x))
  have hb (p) (hp : p ∈ free S (insert x Y)) : |g p| ≤ w x := by
    rw [free_add] at hp
    apply hc _ (hy.ins hp.1)
    rw [free_add]
    exact ⟨hx,fun h => hp.2 (sym S h)⟩
  have he : j.surviving S f Y x =
      ∫ p in free S (insert x Y), j.coeff S Y p * (g p - inc f Y x) ∂S.window.μ := by
    rw [surviving]
    apply integral_congr_ae
    filter_upwards with p
    rw [mixed_swap]
    rfl
  rw [he]
  exact convex_step (free_meas S _) (hw.integrable S).integrableOn hw.nonneg hu.1
    ((mul_le_mul_of_nonneg_left (j.coeff_mass S Y _ (free_meas S _)) hu.1).trans hu.2)
    (hc Y hy _ hx) hb hi.integrableOn

theorem step_controls {u} (hu : Safe S u) (hE : Ceiling S E) (hf : Regular f)
    (hw : Envelope w) (hc : Controls S w f) :
    Controls S (fun p => w p + u * j.grow S E w p) (j.step S u f) := by
  intro Y hy x hx
  have he : inc (j.step S u f) Y x =
      inc f Y x + u * j.surviving S f Y x -
      u * (j.blocked S f Y x + j.correction S f Y x) := by
    have hd := j.act_difference S hf Y x
    unfold inc at hd ⊢
    rw [step,step]
    linear_combination u * hd
  rw [he]
  refine (abs_sub _ _).trans (add_le_add (j.transport_step hu hf hc hy hx) ?_)
  rw [abs_mul,abs_of_nonneg hu.1]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (j.perturbation hE hw hc hy hx)) hu.1

theorem steps_controls {u} (hu : Safe S u) (hE : Ceiling S E) (hf : Regular f)
    (hw : Envelope w) (hc : Controls S w f) (n : ℕ) :
    ∃ v, Envelope v ∧ Controls S v (j.steps S u n f) ∧
      mass S v ≤ Real.exp (n * (u * j.speed E)) * mass S w := by
  induction n with
  | zero =>
    refine ⟨w,hw,hc,?_⟩
    simp
  | succ n ih =>
    obtain ⟨v,hv,hc',hm⟩ := ih
    have hg := j.grow_env S hE.1 hv
    rw [steps_succ]
    refine ⟨_,hv.add (hg.smul hu.1),j.step_controls hu hE (j.steps_reg S u hf n) hv hc',?_⟩
    have hi : mass S (fun p => v p + u * j.grow S E v p) =
        mass S v + u * mass S (j.grow S E v) := by
      rw [mass,integral_add (hv.integrable S) ((hg.integrable S).const_mul u),integral_const_mul]
      rfl
    rw [hi,Nat.cast_succ,add_mul,one_mul,Real.exp_add]
    calc
      _ ≤ (u * j.speed E + 1) * mass S v := by
        linarith only [mul_le_mul_of_nonneg_left (j.grow_mass hE hv) hu.1]
      _ ≤ Real.exp (u * j.speed E) * mass S v :=
        mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (mass_nn S hv)
      _ ≤ _ := (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans_eq (by ring)

end Kind
end RsaFormal.ForceFront.Local
