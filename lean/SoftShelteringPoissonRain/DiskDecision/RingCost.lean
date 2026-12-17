import SoftShelteringPoissonRain.DiskDecision.Aggregate

/-! # Eliminating the external time cutoff on the actual infinite rain -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {I : Finset ℕ} {a : ℝ} {C M : ℝ≥0∞} {F : Query}

def expense (I : Finset ℕ) (C : ℝ≥0∞) :=
  (2:ℝ≥0∞)^(I.card+16*shellCap 0) * ∏ i ∈ I, riskFactor C i

theorem expense_finite (I : Finset ℕ) (h : C ≠ ⊤) : expense I C ≠ ⊤ := by
  exact ENNReal.mul_ne_top (by finiteness) (ENNReal.prod_ne_top fun _ _ =>
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) h)

theorem Plan.offset (hp : Plan I) (m : ℕ) :
    ENNReal.ofReal (epoch (m+1))^shellCap 0 ≤
      (2:ℝ≥0∞)^(I.card+16*shellCap 0) * 2^(∑ i ∈ I, threshold m i) := by
  rw [epoch_power,ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat,← pow_mul,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have he := hp.pay m
  rw [mul_right_comm 16, mul_add, mul_one]
  omega

theorem Plan.cost (hp : Plan I) (ha : RiskBound a C) (z m) :
    outerBound 0 m (epoch (m+1)) * storm {ω | allRings a z I (threshold m) (raw ω)} *
      2^m ≤ expense I C := by
  let D := storm {ω | allRings a z I (threshold m) (raw ω)}
  let B := (2:ℝ≥0∞)^(I.card+16*shellCap 0)
  have h₁ : ((4:ℝ≥0∞)^m)⁻¹ * 2^m ≤ 1 := by
    refine le_trans (mul_le_mul_right (pow_le_pow_left' (by norm_num : (2:ℝ≥0∞) ≤ 4) m) _) ?_
    rw [ENNReal.inv_mul_cancel (by positivity) (by finiteness)]
  have h₂ : ENNReal.ofReal (epoch (m+1))^shellCap 0 * D ≤ expense I C := by
    refine (mul_le_mul_left (hp.offset m) D).trans ?_
    rw [mul_assoc,mul_comm _ D]
    exact mul_le_mul_right (joint_alarms ha z I (threshold m)) B
  unfold outerBound
  rw [mul_right_comm _ _ D,mul_assoc]
  exact (mul_le_of_le_one_right' h₁).trans h₂

theorem fallback_price (hp : Plan I) (ha : RiskBound a C) (hf : TestAt 0 F M)
    (z m) :
    storm {ω | localEvent F z 0 m (epoch (m+1)) (raw ω) ∧
      allRings a z I (threshold m) (raw ω)} * 2^m ≤
    Fintype.card (Index 0) * M * expense I C := by
  have he := local_price (m := m) hf
    (show 1 ≤ epoch (m+1) from one_le_pow₀ (one_le_pow₀ (by norm_num)))
    (rings_meas a z I (threshold m))
    (rings_read ha.small _ (fun i hi => supportRing_halo _ (hp.outer i hi)))
  refine (mul_le_mul_left he _).trans ?_
  rw [mul_assoc,mul_assoc,mul_assoc,mul_assoc]
  have hh := hp.cost ha z m
  rw [mul_assoc] at hh
  exact mul_le_mul_right (mul_le_mul_right hh _) _

theorem plane_regular (z : Point) :
    ∀ᵐ ω ∂storm, RegularRain (arena z) plane (raw ω ∩ space plane) := by
  filter_upwards [regular (arena z) MeasurableSet.univ] with ω hr
  exact ⟨hr.1.sub inter_subset_left,hr.2.1.mono inter_subset_left,
    fun _ h => ⟨h.2,(hr.2.2 h.1).2⟩⟩

def factor (I : Finset ℕ) (C : ℝ≥0∞) :=
  (∑ i ∈ I, (Fintype.card (Index i):ℝ≥0∞)) +
    Fintype.card (Index 0) * expense I C

theorem factor_finite (I : Finset ℕ) (h : C ≠ ⊤) : factor I C ≠ ⊤ := by
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.natCast_ne_top _),
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (expense_finite I h)⟩

/-- A deterministic union over ring cutoffs. Either some annulus has
only early outer labels, or every outer annulus has a raw local alarm.
The second alternative is charged with the first window's test. -/
theorem Plan.report_bound (hp : Plan I) (ha : RiskBound a C)
    (hf : ∀ i ∈ insert 0 I, TestAt i F M) (z m) :
    storm {ω | reported F z m (raw ω)} * 2^m ≤ factor I C * M := by
  let A := fun i => {ω | localEvent F z i m (cutoffTime (threshold m i)) (raw ω)}
  let B := {ω | localEvent F z 0 m (epoch (m+1)) (raw ω) ∧
    allRings a z I (threshold m) (raw ω)}
  have hh : {ω | reported F z m (raw ω)} ≤ᵐ[storm] (⋃ i ∈ I, A i) ∪ B := by
    filter_upwards [plane_regular z,generic_marks] with ω hr hg
    rintro ⟨p,h,ht⟩
    by_cases he : ∃ i ∈ I, byCut z (raw ω) p i (cutoffTime (threshold m i))
    · obtain ⟨i,hi,he⟩ := he
      exact .inl (mem_iUnion₂.mpr ⟨i,hi,h.reading ht hr hg he⟩)
    · push Not at he
      exact .inr (h.fallback ht hr hg ha he)
  refine (mul_le_mul_left ((measure_mono_ae hh).trans (measure_union_le _ _)) _).trans ?_
  rw [add_mul,factor,add_mul,Finset.sum_mul]
  apply add_le_add
  · refine (mul_le_mul_left (measure_biUnion_finset_le I A) _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => good_price (hf _ (Finset.mem_insert_of_mem hi)) z m
  · rw [mul_right_comm _ _ M]
    exact fallback_price hp ha (hf 0 (Finset.mem_insert_self _ _)) z m

end RsaFormal.ForceFront.DiskDecision
