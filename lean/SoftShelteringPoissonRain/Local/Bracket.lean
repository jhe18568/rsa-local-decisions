import SoftShelteringPoissonRain.Local.Difference

/-! # The commutator cancels all disjoint, noninteracting pairs -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Local
open Window

variable {S : Scene}

open Kind

variable {E : ℝ} {f : Test} {w : Pose → ℝ}

private def skew (S : Scene) (f : Test) (Y : State) (x p : Pose) :=
  if S.collide p x then 0 else
    (degree S Y p - degree S Y x) * mixedInc f Y x p

private theorem skew_cancel (S : Scene) (hf : Regular f) (Y : State) :
    IntegrableOn (fun x => ∫ p in free S Y, skew S f Y x p ∂S.window.μ)
      (free S Y) S.window.μ ∧
    (∫ x in free S Y, ∫ p in free S Y, skew S f Y x p ∂S.window.μ ∂S.window.μ) = 0 := by
  let ν := S.window.μ.restrict (free S Y)
  have hm : Measurable (Function.uncurry (skew S f Y)) :=
    Measurable.ite (hit_comp S (u := Prod.snd) (v := Prod.fst) measurable_snd measurable_fst)
      measurable_const
      ((((degree_meas S Y).comp measurable_snd).sub
        ((degree_meas S Y).comp measurable_fst)).mul (mixed_meas hf.1 Y))
  obtain ⟨C,hb⟩ := hf.2
  have hi : Integrable (Function.uncurry (skew S f Y)) (ν.prod ν) := by
    apply int_abs hm (C := total S * (2*C + 2*C))
    intro z
    dsimp only [Function.uncurry,skew]
    split
    · rw [abs_zero]
      have := total_nn S
      have := hb.nonneg
      positivity
    · rw [abs_mul]
      refine mul_le_mul (abs_le.mpr ⟨?_,?_⟩) (mixed_bound hb _ _ _) (abs_nonneg _) (total_nn _)
      · linarith only [degree_total S Y z.1,degree_nn S Y z.2]
      · linarith only [degree_total S Y z.2,degree_nn S Y z.1]
  have he (x p) : skew S f Y x p = -skew S f Y p x := by
    unfold skew
    have h : S.collide p x ↔ S.collide x p := ⟨sym S,sym S⟩
    rw [mixed_swap f Y x p]
    by_cases hx : S.collide x p
    · simp [h,hx]
    · simp only [h,hx,↓reduceIte]
      ring
  refine ⟨hi.integral_prod_left,?_⟩
  have h := integral_integral_swap (f := skew S f Y) hi
  have hh : (∫ p, ∫ x, skew S f Y x p ∂ν ∂ν) =
      -(∫ p, ∫ x, skew S f Y p x ∂ν ∂ν) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards with p
    rw [← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => he x p)
  change (∫ x, ∫ p, skew S f Y x p ∂ν ∂ν) = 0
  linarith only [h.trans hh]

private theorem surviving_eq (S : Scene) (hf : Regular f) (Y : State) (x : Pose) :
    weighted.surviving S f Y x - degree S Y x * plain.surviving S f Y x =
      ∫ p in free S Y, skew S f Y x p ∂S.window.μ := by
  have hm := (mixed_meas hf.1 Y).comp (measurable_prodMk_left (x := x))
  have hmi : Measurable (mixedInc f Y x) := hm
  have hi : Integrable (mixedInc f Y x) S.window.μ := int_abs hmi (mixed_bound hf.2.choose_spec Y x)
  have hu := (hi.bdd_mul (degree_meas S Y).aestronglyMeasurable
    (c := total S) (Filter.Eventually.of_forall fun p =>
      (Real.norm_of_nonneg (degree_nn S Y p)).trans_le (degree_total S Y p)))
  have he : (fun p => skew S f Y x p) = (ban S x)ᶜ.indicator
      (fun p => (degree S Y p - degree S Y x) * mixedInc f Y x p) := by
    funext p
    by_cases hp : S.collide p x <;> simp [indicator,skew,ban,hp]
  simp only [surviving,coeff,one_mul]
  rw [← integral_const_mul,← integral_sub hu.integrableOn (hi.const_mul _).integrableOn,
    he,integral_indicator (ban_meas S x).compl,Measure.restrict_restrict (ban_meas S x).compl,
    inter_comm,free_add]
  simp only [sdiff_eq,sub_mul]

private theorem blocked_le (hE : Ceiling S E) (hf : Regular f) (hw : Envelope w)
    (hc : Controls S w f) {Y} (hy : Legal S Y) {x} (hx : x ∈ free S Y) :
    |weighted.blocked S f Y x - degree S Y x * plain.blocked S f Y x| ≤
      E * transport S w x := by
  rw [blocked,blocked,← integral_const_mul,
    ← integral_sub (weighted.coeff_inc S hf Y Y).integrableOn
      ((plain.coeff_inc S hf Y Y).const_mul _).integrableOn]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hw.restrict_le S (D := removed S Y x) (A := ban S x) inter_subset_right) hE.1.le)
  rw [← integral_const_mul]
  apply abs_int_le (removed_meas S Y x) ((hw.integrable S).const_mul _).integrableOn
  intro p hp
  simp only [coeff,one_mul,← sub_mul,abs_mul]
  have he : |degree S Y p - degree S Y x| ≤ E := by
    rw [abs_le]
    constructor <;> linarith only [degree_le S hE Y hp.1.1,degree_le S hE Y hx.1,
      degree_nn S Y p,degree_nn S Y x]
  exact mul_le_mul he (hc _ hy _ hp.1) (abs_nonneg _) hE.1.le

/-- The two surviving costs are bounded by E K w and K² w. Using the
difference of two nonnegative degrees in [0,E] even saves one E². -/
theorem bracket (hE : Ceiling S E) (hf : Regular f) (hw : Envelope w)
    (hc : Controls S w f) {Y} (hy : Legal S Y) :
    |plain.act S (weighted.act S f) Y - weighted.act S (plain.act S f) Y| ≤
      2 * E^2 * mass S w := by
  obtain ⟨hi,hu⟩ := skew_cancel S hf Y
  rw [act,act,← integral_sub (plain.coeff_inc S (weighted.act_reg S hf) Y Y).integrableOn
    (weighted.coeff_inc S (plain.act_reg S hf) Y Y).integrableOn]
  have ht := transport_env S hw
  have hk := transport_env S ht
  have he := (ht.smul hE.1.le).add hk
  have hdiff : IntegrableOn (fun x => plain.coeff S Y x * inc (weighted.act S f) Y x -
      weighted.coeff S Y x * inc (plain.act S f) Y x) (free S Y) S.window.μ :=
    ((plain.coeff_inc S (weighted.act_reg S hf) Y Y).sub
      (weighted.coeff_inc S (plain.act_reg S hf) Y Y)).integrableOn
  refine le_trans ?_ ((he.le_mass S (free S Y)).trans
    (show mass S (weighted.grow S E w) ≤ 2 * E^2 * mass S w from weighted.grow_mass hE hw))
  rw [← sub_zero (∫ x in free S Y, _ ∂S.window.μ),← hu,← integral_sub hdiff hi]
  apply abs_int_le (free_meas S Y) (he.integrable S).integrableOn
  intro x hx
  rw [← surviving_eq S hf Y x]
  have h₁ := blocked_le hE hf hw hc hy hx
  have h₂ : |changed S f Y x| ≤ transport S (transport S w) x := by
    refine le_trans ?_ (common_weight S hw Y x (free S (insert x Y)))
    apply abs_int_le (free_meas S _) (((common_env S Y x).mul hw).integrable S).integrableOn
    intro p hp
    rw [abs_mul,abs_of_nonneg ((common_env S Y x).nonneg _)]
    exact mul_le_mul_of_nonneg_left (hc _ (hy.ins hx) _ hp) ((common_env S Y x).nonneg p)
  simp only [coeff,one_mul,act_difference _ S hf,correction]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).2],
    by linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).1]⟩

/-- Commuting through a positive Euler product requires paying only
the local commutator at each factor. -/
theorem steps_bracket (hE : Ceiling S E) (hf : Regular f)
    (hw : Envelope w) (hc : Controls S w f) {u} (hu : Safe S u)
    (n : ℕ) {Y} (hy : Legal S Y) :
    |plain.act S (weighted.steps S u n f) Y - weighted.steps S u n (plain.act S f) Y| ≤
      n * u * (2 * E^2) * (Real.exp (n * (u * (2 * E^2))) * mass S w) := by
  induction n generalizing Y with
  | zero => simp [steps]
  | succ n ih =>
    let F := weighted.steps S u n f
    let G := weighted.steps S u n (plain.act S f)
    have hF : Regular F := weighted.steps_reg S u hf n
    have hG : Regular G := weighted.steps_reg S u (plain.act_reg S hf) n
    have hL := plain.act_reg S hF
    have he : plain.act S (weighted.steps S u (n+1) f) Y -
        weighted.steps S u (n+1) (plain.act S f) Y =
        weighted.step S u (fun X => plain.act S F X - G X) Y +
        u * (plain.act S (weighted.act S F) Y - weighted.act S (plain.act S F) Y) := by
      rw [steps_succ,steps_succ,weighted.step_sub _ _ hL hG]
      change plain.act S (fun X => F X + u * weighted.act S F X) Y - weighted.step S u G Y = _
      rw [plain.act_add S hF ((weighted.act_reg S hF).scale u),plain.act_mul]
      simp only [step]
      ring
    obtain ⟨v,hv,hc',hm⟩ := weighted.steps_controls hu hE hf hw hc n
    have hbr := (bracket hE hF hv hc' hy).trans (mul_le_mul_of_nonneg_left hm
      (by positivity : 0 ≤ 2*E^2))
    have hst := weighted.step_at hu (hL.sub hG) (Y := Y) (ih hy)
      (fun p hp => ih (hy.ins hp))
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hu.1]
    refine (add_le_add hst (mul_le_mul_of_nonneg_left hbr hu.1)).trans ?_
    have hu' := hu.1
    have hw' := mass_nn S hw
    simp only [speed,Nat.cast_succ]
    calc
      _ = (n+1:ℝ)*u*(2*E^2)*(Real.exp (n*(u*(2*E^2))) * mass S w) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))) hw')
        (by positivity)

end RsaFormal.ForceFront.Local
