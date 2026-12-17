import SoftShelteringPoissonRain.Positive.Ground

/-! # Eliminating a single interarrival interval by exact integration -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Clocks
open Real

def rate (p : ℝ) (d : ℕ → ℝ) (J : Finset ℕ) := p + ∑ j ∈ J, d j

def line (p a : ℝ) (d b : ℕ → ℝ) (J : Finset ℕ) (s : ℝ) :=
  exp (-(p*s+a)) * ∏ j ∈ J, (1 - exp (-(d j*s+b j)))

variable {p a : ℝ} {d b : ℕ → ℝ} {J : Finset ℕ}

theorem line_cont (p a d b J) : Continuous (line p a d b J) := by unfold line; fun_prop

theorem line_nn (hd : ∀ j ∈ J, 0 ≤ d j) (hb : ∀ j ∈ J, 0 ≤ b j)
    (p a : ℝ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ line p a d b J s :=
  mul_nonneg (exp_pos _).le (Finset.prod_nonneg fun i hi =>
    sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr
      (add_nonneg (mul_nonneg (hd i hi) hs) (hb i hi)))))

theorem line_le (ha : 0 ≤ a) (hd : ∀ j ∈ J, 0 ≤ d j) (hb : ∀ j ∈ J, 0 ≤ b j)
    (p : ℝ) {s : ℝ} (hs : 0 ≤ s) : line p a d b J s ≤ exp (-p*s) := by
  refine le_trans (mul_le_of_le_one_right (exp_pos _).le (Finset.prod_le_one₀
    (fun i hi => sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr
      (add_nonneg (mul_nonneg (hd i hi) hs) (hb i hi)))))
      (fun _ _ => sub_le_self _ (exp_pos _).le))) ?_
  exact exp_le_exp.mpr (by linarith)

theorem line_int (hp : 0 < p) (ha : 0 ≤ a) (hd : ∀ j ∈ J, 0 ≤ d j)
    (hb : ∀ j ∈ J, 0 ≤ b j) : Integrable (line p a d b J) times := by
  refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos hp) 0).mono'
    (line_cont _ _ _ _ _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with s hs
  have h := (show 0 < s from hs).le
  exact (Real.norm_of_nonneg (line_nn hd hb p a h)).trans_le (line_le ha hd hb p h)

theorem line_zero (hp : 0 < p) (ha : 0 ≤ a) (hd : ∀ j ∈ J, 0 ≤ d j)
    (hb : ∀ j ∈ J, 0 ≤ b j) : Tendsto (line p a d b J) atTop (nhds 0) := by
  have he : Tendsto (fun x : ℝ => exp (-p*x)) atTop (nhds 0) := by
    simpa only [Function.comp_def,id_eq,neg_mul] using
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hp))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    ((eventually_ge_atTop (0:ℝ)).mono fun _ h => line_nn hd hb p a h)
    ((eventually_ge_atTop (0:ℝ)).mono fun _ h => line_le ha hd hb p h)

theorem single_deriv (d b s : ℝ) : HasDerivAt (fun x => exp (-(d*x+b)))
    (-d * exp (-(d*s+b))) s := by
  convert ((((hasDerivAt_id' s).const_mul d).add_const b).neg).exp using 1
  simp only [Pi.neg_apply]
  ring

theorem line_deriv (p a d b J s) : HasDerivAt (line p a d b J)
    ((∑ j ∈ J, d j * line p a d b (J.erase j) s) - rate p d J * line p a d b J s) s := by
  let f := fun j x => 1 - exp (-(d j*x+b j))
  have h (j : ℕ) (_hj : j ∈ J) : HasDerivAt (f j) (d j * (1 - f j s)) s := by
    convert (single_deriv (d j) (b j) s).const_sub 1 using 1
    unfold f
    ring
  have hx := (single_deriv p a s).mul (HasDerivAt.finsetProd h)
  have he : (fun x => exp (-(p*x+a))) * ∏ j ∈ J, f j = line p a d b J := by
    funext x
    rw [Pi.mul_apply,Finset.prod_apply]; rfl
  rw [he] at hx
  convert hx using 1
  rw [Finset.prod_apply,rate,add_mul,Finset.sum_mul,Finset.mul_sum]
  rw [sub_add_eq_sub_sub,sub_right_comm,← Finset.sum_sub_distrib]
  unfold line
  rw [show (fun i => 1 - exp (-(d i*s+b i))) = (fun i => f i s) by rfl]
  rw [sub_eq_add_neg,add_comm]
  apply congrArg₂ (· + ·)
  · ring
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.mul_prod_erase J (fun j => f j s) hi,smul_eq_mul]
    ring

end Clocks
end RsaFormal.ForceFront.Positive
