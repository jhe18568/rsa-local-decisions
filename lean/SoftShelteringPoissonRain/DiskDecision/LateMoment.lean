import SoftShelteringPoissonRain.DiskDecision.LabelCount
import SoftShelteringPoissonRain.DiskDecision.LateMark

/-! # Late fourth winners with possible intervening filling of the circumdisk -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


/-- Both variants use the same general moment argument. Their contact
estimates and the hypotheses needed to transfer the tests differ. -/
theorem fourth_price (R : Point → ℝ → Rule 4) {F : (Unit → ℝ) → Query}
    (hF : Estimable F costs) (hm : ∀ z v, (R z v).Borel) (hl : ∀ z v, (R z v).Local z)
    (hr : ∀ z v, (R z v).Records z lastTime (F (oneRow (2*v)))) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ v, 0 ≤ v → ∀ z, moment (R z v) lastTime ≤ C * ENNReal.ofReal v := by
  apply extend_linear
  · obtain ⟨δ,hd,C,hC,h⟩ := circle_price hF
    exact ⟨δ,hd,C,hC,fun v hv z =>
      h _ hv z _ (hm z v) (hl z v) (hr z v)⟩
  · obtain ⟨D,hD,h⟩ := local_moment 4
    exact ⟨D,hD,fun v _ z =>
      h z (R z v) _ (hm z v) (hl z v) lastTime_meas (fun _ _ _ => ⟨3,rfl⟩)⟩

theorem filled_moment :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ v, 0 ≤ v → ∀ z,
      moment (Candidate z v) lastTime ≤ C * ENNReal.ofReal v :=
  fourth_price Candidate late_ok candidate_meas (fun _ _ _ _ h => h.local) candidate_records

theorem circle_moment (last : Bool) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ v, 0 ≤ v → ∀ z,
      moment (circles last z v) lastTime ≤ C * ENNReal.ofReal v := by
  cases last
  · exact fourth_price (circles false) late_ok (circles_meas _) (circles_local _) anchor_records
  · exact fourth_price (circles true) one_ok (circles_meas _) (circles_local _) last_records

theorem late_fourth (last : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Point) (v : ℝ), v ∈ Icc (0:ℝ) (1/4) →
      moment (circles last z v) lastTime ≤ ENNReal.ofReal (C*v) ∧
      number (circles last z v) ≤ ENNReal.ofReal (C*v) ∧
      ∀ S : ℝ, 1 ≤ S →
        number ((circles last z v).after lastTime S) ≤
          ENNReal.ofReal (C*v*S^(-timePower)) := by
  obtain ⟨C,hC,hh⟩ := circle_moment last
  refine ⟨C.toReal+1,by positivity,fun z v hv => ?_⟩
  have hm : moment (circles last z v) lastTime ≤ ENNReal.ofReal ((C.toReal+1)*v) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact (hh v hv.1 z).trans (mul_le_mul_left
      ((ENNReal.ofReal_toReal hC).symm.le.trans
        (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))) _)
  refine ⟨hm,(number_le (circles_local last z v) (t := lastTime)
    (fun _ _ _ => ⟨3,rfl⟩)).trans hm,fun S hS => ?_⟩
  rw [ENNReal.ofReal_mul (mul_nonneg (by positivity : 0 ≤ C.toReal+1) hv.1)]
  exact (after_le _ _ (zero_lt_one.trans_le hS)).trans (mul_le_mul_left hm _)

theorem moment_sum (last z v) :
    moment (circles last z v) lastTime =
      ∫⁻ ω, ∑' q : ↥{q | range q ⊆ raw ω ∧ circles last z v q (raw ω)},
        ENNReal.ofReal ((1+(q.val 3).2) ^ timePower) ∂law plane := by
  apply lintegral_congr
  intro ω
  rw [tally,keys_id]; rfl

theorem late_count (last z v S) :
    number ((circles last z v).after lastTime S) =
      ∫⁻ ω, ({q | range q ⊆ raw ω ∧ circles last z v q (raw ω) ∧ S < (q 3).2}.ncard :
        ℝ≥0∞) ∂law plane :=
  number_eq (Rule.after_local (circles_local last z v) lastTime S)

end RsaFormal.ForceFront.DiskDecision
