import SoftShelteringPoissonRain.DiskDecision.LocalRisk

/-! # A uniform positive-power cutoff for raw local probes -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {z y : Point} {X : Sky}

theorem relocate (h : RegularRain (arena z) plane X) (y : Point) :
    RegularRain (arena y) plane X := by
  refine ⟨?_,h.2⟩
  intro p hp
  obtain ⟨n,hn⟩ := h.1 p hp
  refine ⟨n,fun he => hn ?_⟩
  clear hn hp
  induction n generalizing p with
  | zero => trivial
  | succ n ih =>
    obtain ⟨q,hq,he,hc⟩ := he
    exact ⟨q,hq,he,ih q hc⟩

theorem winners_relocate (z y : Point) (X : Sky) :
    winnersAt (arena z) X = winnersAt (arena y) X := winners_eq (S := arena z) (U := arena y) rfl _

structure RiskBound (a : ℝ) (C : ℝ≥0∞) : Prop where
  small : Small a
  finite : C ≠ ⊤
  price : ∀ z m, storm {ω | risk a z m (raw ω)} * 2^m ≤ C

theorem risk_bound : ∃ a C, RiskBound a C := by
  obtain ⟨a,ha,C,hC,h⟩ := unweighted_early
  let B := ENNReal.ofReal (wideFactor a) + C
  refine ⟨a,1+257*B,ha,by unfold B; finiteness,?_⟩
  intro z m
  rcases Nat.eq_zero_or_pos m with he|hm
  · subst m
    rw [pow_zero,mul_one]
    exact prob_le_one.trans le_self_add
  let A := fun i : Fin 257 => {ω | riskAt a z m i (raw ω)}
  have hh (i : Fin 257) : storm (A i) * 2^m ≤ B := by
    let u := horizon i.val m
    let b := a/u^4
    have hu : 2 ≤ u := horizon_large hm _
    have he : (2:ℝ≥0∞)^m ≤ ENNReal.ofReal u := by
      simpa [ENNReal.ofReal_pow] using ENNReal.ofReal_le_ofReal (horizon_lower i.val m)
    have hp := measure_union_le (μ := storm) {ω | wide z b u (u^20) (raw ω)}
      {ω | early z b u (raw ω)}
    refine (mul_le_mul' hp he).trans ?_
    rw [add_mul]
    exact add_le_add (wide_bound z ha.1.1 hu) (h z u hu)
  have he : {ω | risk a z m (raw ω)} ⊆ ⋃ i, A i :=
    fun _ h => mem_iUnion.mpr (h.resolve_left hm.ne')
  have hs := (measure_mono he).trans (measure_iUnion_le (μ := storm) A)
  rw [tsum_fintype] at hs
  refine (mul_le_mul_left hs _).trans ?_
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum (fun i _ => hh i)).trans ?_
  simp [nsmul_eq_mul]

theorem risk_at_offset {a C} (ha : RiskBound a C)
    (hr : RegularRain (arena z) plane (X ∩ space plane)) (hg : genericTable X)
    {p} (hp : p ∈ winnersAt (arena z) (X ∩ space plane)) (hy : euclid (p.1.2-z) y ≤ 1)
    {m} (ht : cutoffTime m ≤ p.2) : risk a (y+z) m X := by
  have hq := (winners_relocate z (y+z) _).subset hp
  rw [← pose_shift] at hy
  exact late_implies ha.small (relocate hr _) hg hq hy ht

end RsaFormal.ForceFront.DiskDecision
