import SoftShelteringPoissonRain.DiskDecision.Sublevel

/-! # Laplace bounds obtained by charging deterministic free-area layers -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

def radiusCut (T : ℝ) (j : ℕ) := 128*((j:ℝ)+1)/√T

def charge (k j : ℕ) := exp (-(j:ℝ)) * (128*((j:ℝ)+1))^k

def layerTotal (k : ℕ) := ∑' j, charge k j

theorem charge_pos (k j) : 0 < charge k j := by unfold charge; positivity

theorem charge_sum (k) : Summable (charge k) := by
  have he : ‖exp (-1)‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_lt_one_iff]; norm_num
  have h := (summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)^k * exp (-1)^n) 1).mpr (summable_pow_mul_geometric_of_norm_lt_one k he)
  refine (h.mul_left ((128:ℝ)^k/exp (-1))).congr fun j => ?_
  unfold charge
  rw [pow_succ,← exp_nat_mul,show (j:ℝ)*(-1) = -(j:ℝ) by ring]
  push_cast
  rw [mul_pow]
  field_simp

theorem total_pos (k) : 0 < layerTotal k :=
  (charge_sum k).tsum_pos (fun j => (charge_pos k j).le) 0 (charge_pos _ _)

variable {T C : ℝ} {z : Point} {d : Bool}

theorem radiusCut_pos (ht : 0 < T) (j) : 0 < radiusCut T j := by
  unfold radiusCut; positivity

theorem cut_covers (ht : 0 < T) (u : ℝ) :
    u < π/16 * radiusCut T ⌊u*(T/257)⌋₊ ^ 2 := by
  let j := ⌊u*(T/257)⌋₊
  have he : u*(T/257) < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have h₀ : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  have h₁ := mul_le_mul_of_nonneg_right (le_of_lt pi_gt_three)
    (sq_nonneg ((j:ℝ)+1))
  unfold radiusCut
  rw [div_pow,sq_sqrt ht.le,← mul_div_assoc,lt_div_iff₀ ht]
  change u*T < π/16*(128*((j:ℝ)+1))^2
  linarith only [he,h₁,h₀,sq_nonneg (j:ℝ)]

def payment (z : Point) (d : Bool) (T : ℝ) (j : ℕ) :=
  {ω | lowMass z d (radiusCut T j) (raw ω)}.indicator
    (fun _ => ENNReal.ofReal (exp (-(j:ℝ))))

theorem payment_meas (z d T j) : Measurable (payment z d T j) :=
  measurable_const.indicator (low_meas _ _ _)

theorem covered_price (z d) (ht : 0 < T) (ω) :
    ENNReal.ofReal (price z d (T/257) (raw ω)) ≤ ∑' j, payment z d T j ω := by
  by_cases hh : test z d (raw ω)
  · let u := mass z (raw ω)
    let j := ⌊u*(T/257)⌋₊
    refine le_trans ?_ (ENNReal.le_tsum j)
    rw [payment,indicator_of_mem (show ω ∈ {x | lowMass z d (radiusCut T j) (raw x)} from
      ⟨hh,cut_covers ht u⟩),price,ite_eq_left hh]
    have hu : 0 ≤ u := measureReal_nonneg
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (neg_le_neg (Nat.floor_le
      (by positivity : 0 ≤ u*(T/257)))))
  · simp [price,hh]

theorem payment_price (ht : 0 < T)
    (hc : ∀ z s h, 0 < h → (old plane s).real {ω | lowMass z d h (raw ω)} ≤ C*h^degree d)
    (z s j) :
    (∫⁻ ω, payment z d T j ω ∂old plane s) ≤
      ENNReal.ofReal (C/(√T)^degree d * charge (degree d) j) := by
  let A := {ω | lowMass z d (radiusCut T j) (raw ω)}
  have hv := hc z s _ (radiusCut_pos ht j)
  have he : (old plane s) A = ENNReal.ofReal ((old plane s).real A) :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [payment,lintegral_indicator (low_meas _ _ _),setLIntegral_const,he,
    ← ENNReal.ofReal_mul (exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left hv (exp_pos _).le).trans_eq ?_
  rw [radiusCut,charge,div_pow]
  ring

theorem laplace (d : Bool) :
    ∃ K : ℝ, 0 < K ∧ ∀ z s T, 0 < T →
      (∫ x, price z d (T/257) (raw x) ∂old plane s) ≤ K / (√T)^degree d := by
  obtain ⟨C,hC,hb⟩ := sublevel d
  refine ⟨C*layerTotal (degree d),mul_pos hC (total_pos _),?_⟩
  intro z s T ht
  have hp (x) := price_bounds z d (by positivity : 0 ≤ T/257) (raw x)
  have hi : Integrable (fun x => price z d (T/257) (raw x)) (old plane s) :=
    Integrable.of_bound (price_meas _ _ _).aestronglyMeasurable 1 (Eventually.of_forall fun x =>
      (Real.norm_of_nonneg (hp x).1).trans_le (hp x).2)
  apply (ENNReal.ofReal_le_ofReal_iff (by have := total_pos (degree d); positivity)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => (hp x).1)]
  refine (lintegral_mono (covered_price z d ht)).trans ?_
  rw [lintegral_tsum (fun i => (payment_meas _ _ _ i).aemeasurable)]
  refine (ENNReal.tsum_le_tsum (fun i => payment_price ht hb z s i)).trans_eq ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun j => mul_nonneg (by positivity) (charge_pos _ _).le) ((charge_sum _).mul_left _),
    tsum_mul_left,layerTotal]
  congr 1
  ring

theorem uniform_tail (d : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ z T, 0 < T →
      (law plane).real (tail z d T) ≤ C / (√T)^degree d := by
  obtain ⟨K,hK,h⟩ := laplace d
  refine ⟨257*K,by positivity,fun z T hT => ?_⟩
  refine (long_gap z d hT.le).trans (le_trans
    (Finset.sum_le_sum fun i _ => h z (start i (T/257)) T hT) ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num [mul_div_assoc]

end RsaFormal.ForceFront.DiskDecision
