import SoftShelteringPoissonRain.Fluctuation.FiniteTime.Spacings

/-! # Splitting one column from the exact finite-horizon simplex integral -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Clock
open Clocks Real

variable {m : ℕ} {t : ℝ}

theorem slice (f : Vec (m+1) → ℝ) (hf : Continuous f) (ht : 0 < t) :
    (∫ u in domain (m+1) t, f u ∂iidArray times (m+1)) =
      ∫ s in (0:ℝ)..t, ∫ v in domain m (t-s), f (Fin.cons s v) ∂iidArray times m := by
  rw [← integral_indicator (domain_meas _ _),fubini ((domain_int hf t).integrable_indicator
    (domain_meas _ _)),intervalIntegral.integral_of_le ht.le,integral_Ioc_eq_integral_Ioo]
  let g := fun s => ∫ v in domain m (t-s), f (Fin.cons s v) ∂iidArray times m
  have h : (∫ s, (Iio t).indicator g s ∂times) = ∫ s in Ioo 0 t, g s := by
    rw [times,setIntegral_indicator measurableSet_Iio]
    rfl
  refine Eq.trans ?_ h
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  by_cases hs : s < t
  · rw [indicator_of_mem (show s ∈ Iio t from hs)]
    unfold g
    rw [← integral_indicator (domain_meas _ _)]
    apply integral_congr_ae
    refine Eventually.of_forall fun v => ?_
    have he : s+finish v < t ↔ finish v < t-s := by constructor <;> intro <;> linarith
    have hh : (Fin.cons s v : Vec (m+1)) ∈ domain (m+1) t ↔ v ∈ domain m (t-s) := by
      rw [domain,domain,mem_ofPred_eq,mem_ofPred_eq,finish_cons]; exact he
    dsimp only
    by_cases h' : v ∈ domain m (t-s)
    · rw [indicator_of_mem (hh.mpr h'),indicator_of_mem h']
    · rw [indicator_of_notMem (mt hh.mp h'),indicator_of_notMem h']
  · rw [indicator_of_notMem (show s ∉ Iio t from hs)]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [positive_ae m] with v hv
    exact indicator_of_notMem (show (Fin.cons s v : Vec (m+1)) ∉ domain (m+1) t from by
      rw [domain,mem_ofPred_eq,finish_cons]; linarith [finish_nn hv]) _

def bare (r : Seq) (m : ℕ) (t : ℝ) (u : Vec m) :=
  exp (-cost (suffix r m) (fill t u))

theorem bare_cont (r m t) : Continuous (bare r m t) := by
  have h := fill_cont m t
  unfold bare Clocks.cost; fun_prop

theorem bare_cons (r : Seq) (s t : ℝ) (v : Vec m) :
    bare r (m+1) t (Fin.cons s v) = exp (-(r (m+1)*s))*bare r m (t-s) v := by
  rw [bare,fill_cons,cost_cons,suffix_cons,neg_add,exp_add,bare]
  simp [suffix]

theorem scalar_eq (r : Seq) (m : ℕ) (ht : 0 < t) :
    (∫ u in domain m t, bare r m t u ∂iidArray times m) = scalar r m t := by
  induction m generalizing t with
  | zero =>
    rw [iidArray,Measure.pi_of_empty _ (Fin.elim0 : Vec 0),← integral_indicator (domain_meas _ _),integral_dirac,indicator_of_mem
      (show Fin.elim0 ∈ domain 0 t by simp [domain,finish,ht])]
    rw [bare,scalar,Clocks.cost,Fin.sum_univ_castSucc]
    simp [fill,suffix,finish]
    exact .inl (Fin.snoc_last (n := 0) (α := fun _ => ℝ) t Fin.elim0)
  | succ m ih =>
    rw [slice _ (bare_cont _ _ _) ht,scalar_conv,intervalIntegral.integral_of_le ht.le,
      intervalIntegral.integral_of_le ht.le,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    simp_rw [bare_cons,integral_const_mul]
    rw [ih (sub_pos.mpr hs.2)]

end Clock

end RsaFormal.ForceFront.Fluctuation
