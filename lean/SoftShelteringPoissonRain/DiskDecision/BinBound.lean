import SoftShelteringPoissonRain.DiskDecision.Count

/-! # Summing the full contact filtration inside a fixed observation annulus -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {n m : ℕ} {J : Finset (Fin n)} {y : Fin n} {z : Point} {R T : ℝ}
  {S : Set (Table (Fin n))} {C C' : ℝ≥0∞}

def strictPart (S : Set (Table (Fin n))) := {x ∈ S | separatedTable x}

def batch (z : Point) (R : ℝ) (J : Finset (Fin n)) (y : Fin n) (m : ℕ)
    (T : ℝ) (S : Set (Table (Fin n))) :=
  eventAtBin z R J y m T (strictPart S)

theorem strictPart_meas (hs : MeasurableSet S) : MeasurableSet (strictPart S) := by
  have hm (i j : Fin n) : Measurable (fun x : Table (Fin n) => euclid (x i) (x j)) :=
    (dist_cont (continuous_apply i) (continuous_apply j)).measurable
  have ht : Measurable (fun x : Table (Fin n) => separatedTable x) :=
    Measurable.forall fun i => Measurable.forall fun j =>
      measurable_const.imp (measurableSet_lt measurable_const (hm i j)).mem
  exact hs.inter ht.setOf

theorem batch_meas (hs : MeasurableSet S) (z R J y m T) :
    Measurable (fun ω => batch z R J y m T S (raw ω)) :=
  event_bin_meas (strictPart_meas hs) _ _ _ _ _ _

theorem batch_reads (z R) (J : Finset (Fin n)) (y m T S) :
    ReadsPart (space (halo z R)) (batch z R J y m T S) :=
  event_bin_reads _ _ _ _ _ _ _

def overhead (n : ℕ) :=
  ENNReal.ofReal delayFactor * (1+ENNReal.ofReal (timeFactor n))^n * blockPrice n

theorem overhead_finite (n) : overhead n ≠ ⊤ :=
  ENNReal.mul_ne_top (by finiteness) (block_finite n)

def outerPay (T : ℝ) (J : Finset (Fin n)) (m : ℕ) :=
  ENNReal.ofReal T^(Jᶜ).card * (4^m)⁻¹

theorem bin_bill (J : Finset (Fin n)) (T : ℝ) (m : ℕ) (C : ℝ≥0∞) :
    binCost J T m * C * blockPrice n ≤ overhead n * C * outerPay T J m := by
  have he : ENNReal.ofReal (timeFactor n)^J.card ≤ (1+ENNReal.ofReal (timeFactor n))^n :=
    (ENNReal.pow_le_pow_left le_add_self).trans (pow_le_pow_right₀ le_self_add
      ((Finset.card_le_univ J).trans_eq (Fintype.card_fin _)))
  unfold binCost overhead outerPay
  refine le_trans (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left
    (mul_le_mul_left (mul_le_mul_right he _) _) _) _) _) ?_
  exact le_of_eq (by ac_rfl)

theorem sum_depths
    (h : ∀ d, balancedDepth J d → ∀ q, blockSize n*q ≤ maxLevel d →
      localMass z R J y m T (tile R J S d) * 2^q ≤ binCost J T m * C) :
    storm {ω | batch z R J y m T S (raw ω)} ≤ overhead n * C * outerPay T J m := by
  refine (reduce_blocks (U := fun d => {ω | eventAtBin z R J y m T (tile R J S d) (raw ω)})
    (P := balancedDepth J) ?_ h).trans (bin_bill _ _ _ _)
  rintro ω ⟨q,hq,he,hw⟩
  obtain ⟨d,hd,hx⟩ := choose_depth he.places.2 J
  have hc : coords z q ∈ configs (R+4) := by
    intro i
    rw [coords,← show ∀ a : Point, len a = euclid a 0 from fun _ => rfl,len_sub]
    exact (he.space i).2.le
  exact ⟨d,hd,q,hq,{he with places := ⟨he.places.1,hc,hx⟩},hw⟩

theorem batch_standard (hs : MeasurableSet S) (hy : y ∈ J)
    (hc : Rated R J S standard C) (z m T) :
    storm {ω | batch z R J y m T S (raw ω)} ≤ overhead n * C * outerPay T J m := by
  apply sum_depths
  intro d hd q hq
  have hle : q ≤ 3*maxLevel d := by have := block_le hq; omega
  exact (mul_le_mul_right (pow_le_pow_right₀ (by norm_num : (1:ℝ≥0∞) ≤ 2) hle) _).trans
    (rate_standard hs hy hd hc _ _ _)

theorem batch_late (hs : MeasurableSet S) (hy : y ∈ J) (hy' : ∀ i ∈ J, i ≤ y)
    (hc : Rated R J S (specific y) C) (hc' : Rated R J S bonus C') (z m T) :
    storm {ω | batch z R J y m T S (raw ω)} ≤ overhead n * (C+C') * outerPay T J m := by
  apply sum_depths
  exact fun _ hd _ hq => rate_late hs hy hy' hd hc hc' hq _ _ _

theorem square_mono {a b : ℝ≥0∞} (h : a^2 ≤ b^2) : a ≤ b := by
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < (2:ℕ))).mp
  rw [ENNReal.rpow_natCast,ENNReal.rpow_natCast]
  exact h

theorem batch_extra (hs : MeasurableSet S) (hy : y ∈ J)
    (hc : Rated R J S standard C) (hc' : Rated R J S weight C')
    {M : ℝ≥0∞} (hM : C*C' ≤ M^2) (z m T) :
    storm {ω | batch z R J y m T S (raw ω)} ≤ overhead n * M * outerPay T J m := by
  apply sum_depths
  intro d hd q hq
  apply le_trans (mul_le_mul_right (pow_le_pow_right₀ (by norm_num : (1:ℝ≥0∞) ≤ 2) (block_le hq)) _)
  apply square_mono
  rw [mul_pow (binCost _ _ _)]
  exact (rate_pair hs hy hd hc hc' _ _ _).trans (mul_le_mul_right hM _)

end RsaFormal.ForceFront.DiskDecision
