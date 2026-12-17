import SoftShelteringPoissonRain.DiskDecision.SparseLabels

/-! # An integrable raw upper bound for the time cost of a winner near one probe -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {a : ℝ} {z y : Point} {m : ℕ} {p : Atom} {C : ℝ≥0∞} {X D : Sky}

theorem choose_cut (t : ℝ) :
    ∃ m, (m = 0 ∨ cutoffTime m ≤ t) ∧ t < cutoffTime (m+1) := by
  have hx : ∃ m, t < cutoffTime (m+1) := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt t (by norm_num : (1:ℝ) < 2)
    exact ⟨n,hn.trans_le ((pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)).trans
      (horizon_lower 257 _))⟩
  refine ⟨Nat.find hx,?_,Nat.find_spec hx⟩
  rcases Nat.eq_zero_or_pos (Nat.find hx) with he|he
  · exact .inl he
  have hh := Nat.find_min hx (Nat.sub_lt he (by decide : 0 < (1:ℕ)))
  rw [Nat.sub_add_cancel he] at hh
  exact .inr (le_of_not_gt hh)

theorem log_cut (ht : 0 < p.2) (h : p.2 < cutoffTime (m+1)) :
    exp (logFactor*lateLog p) ≤ (3/2:ℝ)^(m+2) := by
  have he := weak_pos
  have ha : 1 + p.2 ≤ (2:ℝ)^(weakExponent*(m+2)) := by
    have hu : 1 ≤ cutoffTime (m+1) := one_le_pow₀ (by norm_num)
    refine le_trans (b := cutoffTime (m+1)*2) (by linarith) ?_
    unfold cutoffTime
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by rw [Nat.mul_succ weakExponent (m+1)]; omega)
  have hd := log_le_log (by positivity) ha
  rw [log_pow,Nat.cast_mul] at hd
  conv_rhs => rw [← exp_log (by norm_num : (0:ℝ) < 3/2),← exp_nat_mul]
  apply exp_le_exp.mpr
  refine (mul_le_mul_of_nonneg_left hd logFactor_pos.le).trans_eq ?_
  have hp := log_pos (show (1:ℝ) < 2 from one_lt_two)
  unfold logFactor
  field_simp

def probeStep (a : ℝ) (y : Point) (m : ℕ) (X : Sky) :=
  if risk a y m X then ENNReal.ofReal ((3/2:ℝ)^(m+2)) else 0

def probeCost (a : ℝ) (y : Point) (X : Sky) := ∑' m, probeStep a y m X

theorem probeStep_meas (a y m) : Measurable (fun ω => probeStep a y m (raw ω)) :=
  Measurable.ite (risk_meas _ _ _).setOf measurable_const measurable_const

theorem probeCost_meas (a y) : Measurable (fun ω => probeCost a y (raw ω)) :=
  Measurable.tsum fun m => probeStep_meas a y m

theorem probeCost_read (ha : Small a) (hs : space (ball y 7) ⊆ D) (X : Sky) :
    probeCost a y X = probeCost a y (X ∩ D) := by
  refine tsum_congr fun m => ?_
  exact if_congr ((risk_reads ha y m).mono hs X) rfl rfl

theorem probeCost_covers (ha : RiskBound a C)
    (hr : RegularRain (arena z) plane (X ∩ space plane)) (hg : genericTable X)
    (hp : p ∈ observed z X) (hy : euclid (p.1.2-z) y ≤ 1) :
    ENNReal.ofReal (exp (logFactor*lateLog p)) ≤ probeCost a (y+z) X := by
  obtain ⟨m,hm,h⟩ := choose_cut p.2
  have he : risk a (y+z) m X :=
    hm.elim (fun h => .inl h) (risk_at_offset ha hr hg hp hy)
  refine le_trans ?_ (ENNReal.le_tsum (f := fun k => probeStep a (y+z) k X) m)
  rw [probeStep,ite_eq_left he]
  exact ENNReal.ofReal_le_ofReal (log_cut (hr.2.2 hp.1).2 h)

def probeBound (C : ℝ≥0∞) := (1-ratio)⁻¹ * (ENNReal.ofReal ((3/2:ℝ)^2)*C)

theorem probeBound_finite (hc : C ≠ ⊤) : probeBound C ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr
    (show ratio < 1 from ENNReal.ofReal_lt_one.mpr (by norm_num))).ne')
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc)

theorem probe_integrable (ha : RiskBound a C) (y) :
    (∫⁻ ω, probeCost a y (raw ω) ∂storm) ≤ probeBound C := by
  unfold probeCost probeBound
  rw [lintegral_tsum (fun m => (probeStep_meas _ _ m).aemeasurable),
    ← ENNReal.tsum_geometric,← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro m
  have he : (fun ω => probeStep a y m (raw ω)) =
      {ω | risk a y m (raw ω)}.indicator (fun _ => ENNReal.ofReal ((3/2:ℝ)^(m+2))) := rfl
  have hh : ENNReal.ofReal ((3/2:ℝ)^(m+2)) =
      ratio^m * ENNReal.ofReal ((3/2:ℝ)^2) * 2^m := by
    rw [show (3/2:ℝ)^(m+2) = (3/4)^m*(3/2)^2*2^m by
      rw [pow_add,mul_right_comm,← mul_pow]; norm_num]
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_pow (by positivity : (0:ℝ) ≤ 2),
      ENNReal.ofReal_ofNat]
    rfl
  rw [he,lintegral_indicator_const (risk_meas _ _ _).setOf,hh,mul_assoc,
    mul_comm ((2:ℝ≥0∞)^m),← mul_assoc (ratio^m)]
  exact mul_le_mul_right (ha.price y m) _

end RsaFormal.ForceFront.DiskDecision
