import SoftShelteringPoissonRain.Fluctuation.FiniteTime.Slice

/-! # Exact integration of every live nonnegative finite clock form -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Clock
open Real Clocks

variable {m : ℕ} {t : ℝ}

def reverse (p : Vec (m+1)) (k : ℕ) := p ⟨m-k,by omega⟩

def rowRates (p : Vec (m+1)) (d : ℕ → Vec (m+1)) (I : Rows) :=
  combinedRate (reverse p) (fun j => reverse (d j)) I

theorem reverse_suffix (p : Vec (m+1)) : suffix (reverse p) m = p := by
  ext i; unfold suffix reverse; congr 1; ext; simp; omega

theorem expanded_cost (p : Vec (m+1)) (d : ℕ → Vec (m+1)) (I : Rows) (u) :
    Clocks.cost (suffix (rowRates p d I) m) u =
      Clocks.cost p u + ∑ j ∈ I, Clocks.cost (d j) u := by
  have he (i : Fin (m+1)) :
      suffix (rowRates p d I) m i = p i + ∑ j ∈ I, d j i := by
    change suffix (reverse p) m i + (∑ j ∈ I, suffix (reverse (d j)) m i) = _
    simp only [reverse_suffix]
  simp only [Clocks.cost,he,add_mul,Finset.sum_mul,Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := I)]

theorem expanded (p : Vec (m+1)) (d : ℕ → Vec (m+1)) (J : Rows) (u) :
    val p d J u = alt J (fun I => exp (-Clocks.cost (suffix (rowRates p d I) m) u)) := by
  simp only [val,sub_eq_add_neg]
  rw [Finset.prod_one_add,Finset.mul_sum,alt]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.prod_neg,← Real.exp_sum,expanded_cost,Finset.sum_neg_distrib,neg_add,exp_add]
  ring

theorem price_integral (p : Vec (m+1)) (d : ℕ → Vec (m+1)) (J : Rows) (ht : 0 < t) :
    (∫ u in domain m t, val p d J (fill t u) ∂iidArray times m) =
      price (reverse p) (fun j => reverse (d j)) J m t := by
  have he (u : Vec m) : val p d J (fill t u) =
      ∑ I ∈ J.powerset, (-1:ℝ)^I.card * bare (rowRates p d I) m t u :=
    expanded _ _ _ _
  have hi (I : Rows) (_ : I ∈ J.powerset) : IntegrableOn
      (fun u => (-1:ℝ)^I.card * bare (rowRates p d I) m t u) (domain m t) (iidArray times m) :=
    (domain_int (bare_cont _ _ _) _).const_mul _
  simp_rw [he]
  rw [integral_finsetSum _ hi]
  simp only [integral_const_mul,scalar_eq _ _ ht,price,alt,rowRates]

def value (F : Form (m+1)) (t : ℝ) :=
  if F.live then ENNReal.ofReal
    (component (reverse F.p) (fun j => reverse (F.d j)) m F.J m F.J t)
  else 0

theorem exact_value {F : Form (m+1)} (hf : F.Nonneg) (ht : 0 < t) :
    (∫⁻ u in domain m t, F.run (fill t u) ∂iidArray times m) = value F t := by
  by_cases h : F.live
  · have hp : IntegrableOn (fun u => val F.p F.d F.J (fill t u)) (domain m t) (iidArray times m) :=
      domain_int ((val_cont _ _ _).comp (fill_cont _ _)) _
    have hn : ∀ᵐ u ∂(iidArray times m).restrict (domain m t), 0 ≤ val F.p F.d F.J (fill t u) := by
      filter_upwards [ae_restrict_of_ae (positive_ae _),ae_restrict_mem (domain_meas _ _)] with u hu he
      exact val_nn hf.2 (fill_pos hu he)
    simp only [Form.run,value,h,ite_true]
    rw [← ofReal_integral_eq_lintegral_ofReal hp hn,price_integral _ _ _ ht,
      component_price _ _ le_rfl (Finset.Subset.refl _)]
  · simp [Form.run,value,h]

end Clock

end RsaFormal.ForceFront.Fluctuation
