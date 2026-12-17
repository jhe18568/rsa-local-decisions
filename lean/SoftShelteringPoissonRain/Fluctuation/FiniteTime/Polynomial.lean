import SoftShelteringPoissonRain.Fluctuation.FiniteTime.MeasurableBuild

/-! # Borel finite Taylor prices for real-valued geometry data -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Clock
open Clocks

variable {E : Type} [MeasurableSpace E] {m : ℕ}

theorem powers_meas {ι : Type} [Fintype ι] [DecidableEq ι] {M : E → Matrix ι ι ℝ}
    (h : ∀ i j, Measurable fun e => M e i j) (k : ℕ) (i j) :
    Measurable fun e => ((M e)^k) i j := by
  induction k generalizing i with
  | zero => simp only [pow_zero]; exact measurable_const
  | succ k ih =>
    simp only [pow_succ',Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun x _ => (h _ _).mul (ih x)

namespace Table

variable {F : E → Form (m+1)} (hf : Table F)
include hf

theorem row (J : Rows) (k) : Measurable (fun e => rowRates (F e).p (F e).d J k) :=
  (hf.base _).add (Finset.measurable_fun_sum _ fun i _ => hf.diff i _)

theorem shift (J : Rows) :
    Measurable fun e => upper (reverse (F e).p) (fun j => reverse ((F e).d j)) m J := by
  have h := Finset.measurable_sup' (Finset.univ_nonempty (α := Fin (m+1)))
    (f := fun i e => rowRates (F e).p (F e).d J i.val) fun i _ => hf.row J _
  let f := fun i : Fin (m+1) => fun e => rowRates (F e).p (F e).d J i.val
  change Measurable fun e => Finset.univ.sup' Finset.univ_nonempty (fun i => f i e)
  have he : (fun e => Finset.univ.sup' Finset.univ_nonempty (fun i => f i e)) =
      Finset.univ.sup' Finset.univ_nonempty f :=
    funext fun e => (Finset.sup'_apply (C := fun _ : E => ℝ) Finset.univ_nonempty f e).symm
  rw [he]
  exact h

theorem polynomial (t : ℝ) (J : Rows) (l : ℕ) :
    Measurable fun e => approx {F e with J := J} t l := by
  let M := fun e => matrix (reverse (F e).p) (fun j => reverse ((F e).d j)) m J
  let a := fun e => upper (reverse (F e).p) (fun j => reverse ((F e).d j)) m J
  have hm (i j) : Measurable fun e => M e i j := by
    unfold M matrix
    simp only [Matrix.of_apply,jump]
    refine (measurable_const.add ?_).sub ((hf.row _ _).mul measurable_const)
    exact Finset.measurable_fun_sum _ fun k _ => (hf.diff _ _).mul measurable_const
  have ha : Measurable a := hf.shift _
  have hn (i j) : Measurable fun e => (t • shifted (M e) (a e)) i j := by
    simp only [shifted,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    exact measurable_const.mul ((hm _ _).add (ha.mul measurable_const))
  have hc : Measurable fun e => partialPrice (M e) t (a e) (state m J m J) (state m J 0 ∅) l :=
    Finset.measurable_fun_sum _ fun n _ => (powers_meas hn n _ _).div_const _
  exact Measurable.ite hf.active.setOf
    (((ha.mul_const t).neg.exp.mul hc).ennreal_ofReal) measurable_const

theorem price (t : ℝ) (l : ℕ) : Measurable fun e => approx (F e) t l := by
  have hm : Measurable fun z : E × Rows => approx {F z.1 with J := z.2} t l :=
    measurable_from_prod_countable_left fun J => hf.polynomial t J l
  exact hm.comp (measurable_id.prodMk hf.rows)

end Table
end Clock

end RsaFormal.ForceFront.Fluctuation
