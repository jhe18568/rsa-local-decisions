import SoftShelteringPoissonRain.Local.Influence

/-! # Closing the insertion estimate without differentiating a supremum -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Local
open Window

variable {S : Scene}

variable {E h s : ℝ} (c : Clock S.T h)

/-- The only step-size conditions used in local stability. -/
def Small (T E h : ℝ) := 0 < h ∧ E*h ≤ 1/4 ∧ 5*(E*h)*(Real.exp (E*T)-1) < 1

def cap (E h s : ℝ) := 5/2 * (E*h)^2 * (Real.exp (E*s) - 1)

theorem cap_nn (hE : 0 < E) (h0 : 0 ≤ s) : 0 ≤ cap E h s :=
  mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hE.le h0)))

theorem cap_growth (hE : 0 < E) (hs : s ≤ S.T) : cap E h s ≤ cap E h S.T :=
  mul_le_mul_of_nonneg_left
    (sub_le_sub (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hE.le)) le_rfl)
    (by positivity)

theorem cap_lt (hE : 0 < E) (hh : Small S.T E h) : cap E h S.T < E*h/2 := by
  have h := mul_lt_mul_of_pos_left hh.2.2 (mul_pos hE hh.1)
  unfold cap
  linarith only [h]

abbrev Site (S : Scene) := {z : State × Pose // Legal S z.1 ∧ z.2 ∈ free S z.1}

/-- The large rough constant multiplies only the hypothetical excess over
the barrier. The comparison theorem forces that excess to vanish. -/
theorem corrected_bound (hE : Ceiling S E) (hh : Small S.T E h)
    (hs : s ∈ Icc 0 S.T) : Trial c s (cap E h s) := by
  let L := 4/3 * total S
  let d := E*h/2 - cap E h S.T
  let B := 2 * ((rough S + 1 + h/2 * total S) * total S)
  let C := E + B / d
  have hd : 0 < d := sub_pos.mpr (cap_lt hE.1 hh)
  have hB : 0 ≤ B := by
    unfold B
    have := total_nn S
    have := rough_pos S
    have := hh.1
    positivity
  have hL : 0 ≤ L := mul_nonneg (by norm_num) (total_nn S)
  have hC : 0 ≤ C := add_nonneg hE.1.le (div_nonneg hB hd.le)
  let g (t : ℝ) (i : Site S) := inc (corrected c t) i.1.1 i.1.2
  let dg (t : ℝ) (i : Site S) := inc (resid c t) i.1.1 i.1.2
  let db (t : ℝ) := E * (cap E h t + 5/2*(E*h)^2)
  have hdb (t) : HasDerivAt (cap E h) (db t) t := by
    convert ((((hasDerivAt_id' t).const_mul E).exp.sub_const 1).const_mul (5/2*(E*h)^2)) using 1
    · rfl
    unfold db cap
    ring
  have he : ∀ t ∈ Icc 0 S.T, ∀ i, |g t i| ≤ cap E h t := by
    refine compare_abs S.pos.le (exceptions c) (g := g) (d := dg) (b := cap E h) (b' := db)
      (fun i => (corrected_cont c (insert i.1.2 i.1.1)).sub (corrected_cont c i.1.1))
      (continuous_iff_continuousAt.mpr fun t => (hdb t).continuousAt).continuousOn
      (fun t ht hn i => (corrected_deriv c ⟨ht,hn⟩ (insert i.1.2 i.1.1)).sub
        (corrected_deriv c ⟨ht,hn⟩ i.1.1))
      (fun t _ _ => hdb t)
      (fun i => by simp [g,inc,corrected_start,cap])
      ⟨2 * (logCap S + (h^2/8)*total S^2),fun t ht i =>
        ((corrected_bdd c ht).diff i.1.1 i.1.2).trans
          (le_add_of_nonneg_right (cap_nn hE.1 ht.1))⟩ hL hC ?_
    intro t ht hn M hM hm i r hr
    have ht' : interiorTime c t := ⟨ht,hn⟩
    have hgap : 0 ≤ cap E h t + M - r * g t i := sub_nonneg.mpr ((sign_le hr).trans (hm i))
    by_cases hsmall : M ≤ d
    · have hcap : cap E h t + M ≤ E*h/2 := by
        unfold d at hsmall
        linarith only [hsmall,cap_growth (h := h) hE.1 ht.2.le]
      have htrial : Trial c t (cap E h t + M) := fun Y hy x hx => hm ⟨(Y,x),hy,hx⟩
      have hin := influence c ht' hE hh.2.1 hcap htrial i.2.1 i.2.2 hr
      change r * dg t i ≤ L * (cap E h t + M - r * g t i) +
        E * (cap E h t + M + 5/2*(E*h)^2) at hin
      have h' : E * M ≤ C * M :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (div_nonneg hB hd.le)) hM
      unfold db
      linarith only [hin,h']
    · have hcoarse : r * dg t i ≤ B := (sign_le hr).trans
        ((resid_bdd c ht').diff i.1.1 i.1.2)
      have hcost : B ≤ C * M := by
        have h₀ : B = (B / d) * d := (div_mul_cancel₀ B hd.ne').symm
        exact h₀.trans_le (mul_le_mul (le_add_of_nonneg_left hE.1.le)
          (le_of_not_ge hsmall) hd.le hC)
      have hdb0 : 0 ≤ db t := mul_nonneg hE.1.le
        (add_nonneg (cap_nn hE.1 ht.1.le) (by positivity))
      exact hcoarse.trans (hcost.trans (le_add_of_nonneg_left (add_nonneg hdb0 (mul_nonneg hL hgap))))
  exact fun Y hy x hx => he s hs ⟨(Y,x),hy,hx⟩

/-- The rate and the O(k²) residual, uniformly over all legal states. -/
theorem rate_estimate (hE : Ceiling S E) (hh : Small S.T E h)
    (hs : interiorTime c s) {Y} (hy : Legal S Y) {p} (hp : p ∈ free S Y) :
    rateAt c s Y p ≤ 4/3 ∧ |rho c s Y p| ≤ 5/2 * (E*h)^2 * Real.exp (E*s) := by
  have hm := (cap_growth (h := h) hE.1 hs.1.2.le).trans (cap_lt hE.1 hh).le
  obtain ⟨ha,hb⟩ := argument_bound c hs hE hh.2.1 hm
    (corrected_bound c hE hh (Ioo_subset_Icc_self hs.1)) hy hp
  refine ⟨(exp_small (ha.trans (by linarith only [hh.2.1]))).2.1,?_⟩
  unfold cap at hb
  linarith only [hb,sq_nonneg (E*h)]

end RsaFormal.ForceFront.Local
