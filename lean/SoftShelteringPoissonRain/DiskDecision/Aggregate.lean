import SoftShelteringPoissonRain.DiskDecision.Readout

/-! # Applying a measurable positional envelope before factoring exterior evidence -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

def TestAt (i : ℕ) (F : Query) (C : ℝ≥0∞) :=
  ∀ n, n ≤ capacityAt i → ∀ y : Fin n, Tested (radius i) y (F n y) C

def outerBound (i m : ℕ) (T : ℝ) := ENNReal.ofReal T^shellCap i * ((4:ℝ≥0∞)^m)⁻¹

variable {i m : ℕ} {T : ℝ} {F : Query} {z : Point} {C : ℝ≥0∞} {P : Sky → Prop}

theorem batch_cover {n : ℕ} {J : Finset (Fin n)} {y : Fin n}
    {S A : Set (Table (Fin n))} {R : ℝ} {X : Sky}
    (h : ∀ x ∈ S, x ∈ configs (R+4) → Spaced x → x ∈ A)
    (hx : batch z R J y m T S X) : batch z R J y m T A X := by
  obtain ⟨q,hq,he,hw⟩ := hx
  have hh := he.places.2
  have hs : Spaced (coords z q) := fun i j h => (hh i j h).le
  have hc : coords z q ∈ configs (R+4) := by
    intro j
    change len ((q j).1.2-z) ≤ R+4
    rw [len_sub]
    exact (he.space j).2.le
  exact ⟨q,hq,{he with places := ⟨h _ he.places.1 hc hs,hh⟩},hw⟩

theorem read_price (hf : TestAt i F C) (hT : 1 ≤ T) (c : Index i)
    (hp : Measurable fun ω => P (raw ω)) (hr : ReadsPart (space (halo z (radius i)))ᶜ P) :
    storm {ω | reading F z i m T c (raw ω) ∧ P (raw ω)} ≤
      C * outerBound i m T * storm {ω | P (raw ω)} := by
  by_cases hv : validIndex c
  · obtain ⟨A,ha,hh,he⟩ := hf c.1.val (Nat.le_of_lt_succ c.1.isLt) c.2.1
    have hi := parts (show MeasurableSet (space (halo z (radius i))) from
        (ball_meas _ _).preimage measurable_fst) (batch_meas ha _ _ c.2.2 c.2.1 m T) hp
      (batch_reads _ _ _ _ _ _ _) hr
    refine le_trans (b := storm {ω | batch z (radius i) c.2.2 c.2.1 m T A (raw ω) ∧ P (raw ω)})
      (measure_mono fun _ h => ⟨batch_cover hh h.1.2,h.2⟩) (hi.trans_le ?_)
    apply mul_le_mul_left
    refine (he _ hv.1 hv.2.1 z m T).trans (mul_le_mul_right ?_ _)
    have hh : (1:ℝ≥0∞) ≤ ENNReal.ofReal T := by simpa using ENNReal.ofReal_le_ofReal hT
    exact mul_le_mul_left (pow_le_pow_right₀ hh hv.2.2) _
  · simp [reading,hv]

theorem local_price (hf : TestAt i F C) (hT : 1 ≤ T)
    (hp : Measurable fun ω => P (raw ω)) (hr : ReadsPart (space (halo z (radius i)))ᶜ P) :
    storm {ω | localEvent F z i m T (raw ω) ∧ P (raw ω)} ≤
      Fintype.card (Index i) * (C * outerBound i m T * storm {ω | P (raw ω)}) := by
  have hs : {ω | localEvent F z i m T (raw ω) ∧ P (raw ω)} ⊆
      ⋃ c : Index i, {ω | reading F z i m T c (raw ω) ∧ P (raw ω)} := by
    rintro ω ⟨⟨c,h⟩,hp⟩
    exact mem_iUnion.mpr ⟨c,h,hp⟩
  refine (measure_mono hs).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  refine (Finset.sum_le_sum (fun c _ => read_price hf hT c hp hr)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem cutoff_pay (i m) :
    outerBound i m (cutoffTime (threshold m i)) * 2^m ≤ 1 := by
  have he : ENNReal.ofReal (cutoffTime (threshold m i))^shellCap i ≤ 2^m := by
    rw [cutoffTime,ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (threshold_budget m i)
  rw [outerBound,mul_right_comm]
  refine (mul_le_mul_left (mul_le_mul_left he _) _).trans ?_
  rw [← mul_pow,show (2:ℝ≥0∞)*2 = 4 by norm_num,ENNReal.mul_inv_cancel
    (by positivity) (by finiteness)]

theorem good_price (hf : TestAt i F C) (z m) :
    storm {ω | localEvent F z i m (cutoffTime (threshold m i)) (raw ω)} * 2^m ≤
      Fintype.card (Index i) * C := by
  have hp := local_price (P := fun _ => True) (m := m) (z := z) hf
    (show 1 ≤ cutoffTime (threshold m i) from one_le_pow₀ (by norm_num)) measurable_const
    (fun _ => Iff.rfl)
  simp only [and_true,ofPred_true,measure_univ,mul_one] at hp
  refine (mul_le_mul_left hp _).trans ?_
  rw [mul_assoc,mul_assoc]
  simpa only [mul_one] using mul_le_mul_right (mul_le_mul_right (cutoff_pay i m) C)
    (Fintype.card (Index i) : ℝ≥0∞)

end RsaFormal.ForceFront.DiskDecision
