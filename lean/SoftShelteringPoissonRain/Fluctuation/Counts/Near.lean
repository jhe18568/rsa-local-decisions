import SoftShelteringPoissonRain.Fluctuation.Counts.Limit

/-! # Certified finite subcell reads and the area-normalized lattice error -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Grid

namespace Counts

variable {S : Scene} {d t η : ℝ} {T : ℝ≥0∞} {m : ℕ} (P : Division S (poses 0 d))

def estimator (m : ℕ) (w : Site → ℝ) (f : Site → P.ι → P.ι → ℝ) :=
  (∑ i ∈ block m, w i * ∑ a, ∑ b, f i a b) / d^2

def nearBudget (m : ℕ) (η : ℝ) :=
  3*η*P.pieces^2*(8*(m:ℝ)+1)^2 / (2*d^2)

theorem estimate (hd : 0 < d) (hr : enclosing S (d/2))
    {w : Site → ℝ} (hw : ∀ i, w i ∈ Icc (0:ℝ) 1)
    {f : Site → P.ι → P.ι → ℝ}
    (he : ∀ i ∈ block m, ∀ a b : P.ι, |f i a b -
      K S plane (P.cell a) ((P.moved (centre 0 d i)).cell b) T| ≤ 3/2*η) :
    |estimator P m w f - weighted S T d w| ≤
      nearBudget P m η + tail S T d m / d^2 := by
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ ((abs_sub_comm _ _).trans_le
    (truncate hd hr T m hw)))
  rw [estimator,← sub_div,abs_div,abs_of_nonneg (sq_nonneg d),← Finset.sum_sub_distrib]
  have h (i) (hi : i ∈ block m) :
      |w i * (∑ a, ∑ b, f i a b) - w i * cellCov S T d i| ≤ P.pieces^2*(3/2*η) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (hw i).1,count_cov P]
    simp only [← Finset.sum_sub_distrib]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hw i).2).trans
      (matrix_abs_bound (ι := P.ι) _ (he i hi))
  refine (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum h)) (sq_nonneg d)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,block_card,nearBudget]
  push_cast
  ring

theorem lattice_cost (hd : 0 < d) (hr : enclosing S (d/2)) (ha : start S d t m)
    {w : Site → ℝ} (hw : ∀ i, w i ∈ Icc (0:ℝ) 1)
    (q : Site → P.ι → P.ι → Quotes)
    (hq : ∀ i ∈ block m, ∀ a b : P.ι, (q i a b).valid S T (P.cell a)
      ((P.moved (centre 0 d i)).cell b) η) :
    |estimator P m w (fun i a b => (q i a b).mid) - weighted S T d w| ≤
      nearBudget P m η + P.pieces^2 * R m / d^2 := by
  refine le_trans (estimate P hd hr hw ?_)
    (add_le_add le_rfl (div_le_div_of_nonneg_right (all_tail P hd hr ha T) (sq_nonneg d)))
  intro i hi a b
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hq i hi a b
  exact three_windows plane_meas (P.meas a) ((P.moved (centre 0 d i)).meas b) h₁ h₂ h₃ h₄ h₅ h₆

end Counts

end RsaFormal.ForceFront.Fluctuation
