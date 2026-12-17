import SoftShelteringPoissonRain.Fluctuation.FiniteTime.Scalar

/-! # A signed identity used only to prove the positive matrix representation -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Clock

abbrev Rows := Finset ℕ
abbrev Rates := ℕ → Seq

def alt (J : Rows) (f : Rows → ℝ) := ∑ I ∈ J.powerset, (-1:ℝ)^I.card*f I

def combinedRate (p : Seq) (d : Rates) (J : Rows) (k : ℕ) := p k + ∑ j ∈ J, d j k

def price (p : Seq) (d : Rates) (J : Rows) (k : ℕ) (t : ℝ) :=
  alt J fun I => scalar (combinedRate p d I) k t

theorem alt_empty_test (J : Rows) : alt J (fun _ => 1) = if J = ∅ then 1 else 0 := by
  simp only [alt,mul_one]
  exact_mod_cast (Finset.sum_powerset_neg_one_pow_card (x := J))

theorem price_zero (p d J k) : price p d J k 0 = if k = 0 ∧ J = ∅ then 1 else 0 := by
  simp only [price,scalar_zero]
  by_cases h : k = 0
  · simp only [h,ite_true,true_and,alt_empty_test]
  · simp [h,alt]

theorem alt_row (J : Rows) (j : ℕ) (f : Rows → ℝ) :
    (∑ I ∈ J.powerset, if j ∈ I then (-1:ℝ)^I.card*f I else 0) =
      alt J f - alt (J.erase j) f := by
  have he : J.powerset.filter (fun I => j ∉ I) = (J.erase j).powerset := by
    ext I
    simp only [Finset.mem_filter,Finset.mem_powerset]
    exact ⟨fun h _ hi => Finset.mem_erase.mpr ⟨by rintro rfl; exact h.2 hi,h.1 hi⟩,
      fun h => ⟨fun _ hi => (Finset.mem_erase.mp (h hi)).2,
        fun hi => (Finset.mem_erase.mp (h hi)).1 rfl⟩⟩
  rw [eq_sub_iff_add_eq,alt,alt,← he,Finset.sum_filter,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun I _ => by by_cases h : j ∈ I <;> simp [h]

theorem charges (J : Rows) (f : Rows → ℝ) (d : Seq) :
    alt J (fun I => (∑ j ∈ I, d j)*f I) =
      (∑ j ∈ J, d j)*alt J f - ∑ j ∈ J, d j*alt (J.erase j) f := by
  rw [Finset.sum_mul,← Finset.sum_sub_distrib]
  simp_rw [← mul_sub,← alt_row,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I hI => ?_
  have hs := Finset.mem_powerset.mp hI
  dsimp only
  rw [← Finset.sum_subset hs (f := fun j => d j *
    (if j ∈ I then (-1:ℝ)^I.card*f I else 0)) (fun j _ hj => by simp [hj]),
    Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_left hj]; ring

theorem diagonal_sum (p : Seq) (d : Rates) (J : Rows) (k) (f : Rows → ℝ) :
    alt J (fun I => combinedRate p d I k*f I) =
      combinedRate p d J k*alt J f - ∑ j ∈ J, d j k*alt (J.erase j) f := by
  let r := fun j => d j k
  have he : alt J (fun I => combinedRate p d I k*f I) =
      p k * alt J f + alt J (fun I => (∑ j ∈ I, r j)*f I) := by
    rw [alt,alt,alt,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by unfold combinedRate r; ring
  rw [he,charges,combinedRate,add_mul]
  unfold r
  ring

def jump (p : Seq) (d : Rates) (J : Rows) (k : ℕ) (f : ℕ → Rows → ℝ) :=
  (if k = 0 then 0 else f (k-1) J) + (∑ j ∈ J, d j k*f k (J.erase j)) -
    combinedRate p d J k * f k J

theorem price_deriv (p d J k t) :
    HasDerivAt (price p d J k) (jump p d J k (fun i I => price p d I i t)) t := by
  let f := fun I => scalar (combinedRate p d I) k t
  have h := HasDerivAt.fun_sum (u := J.powerset) (fun I _ =>
    (scalar_deriv (combinedRate p d I) k t).const_mul ((-1:ℝ)^I.card))
  refine h.congr_deriv ?_
  simp only [mul_sub,Finset.sum_sub_distrib]
  change _ - alt J (fun I => combinedRate p d I k * f I) = _
  rw [diagonal_sum,jump]
  change _ - (combinedRate p d J k * price p d J k t -
    ∑ j ∈ J, d j k * price p d (J.erase j) k t) = _
  split <;> simp only [*,mul_zero,Finset.sum_const_zero,price,alt] <;> ring

end Clock

end RsaFormal.ForceFront.Fluctuation
