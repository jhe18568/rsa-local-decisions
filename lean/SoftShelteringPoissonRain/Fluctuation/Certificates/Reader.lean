import SoftShelteringPoissonRain.Fluctuation.Certificates.CountSearch

/-! # One position-only interval at all horizons, including the zero-time convention -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Probe

variable {S : Scene}

/-- At positive finite time use the nonnegative degree-n polynomial,
at infinity the triangular quotient recurrence. -/
def positionsOnly (a : Probe S) (n : ℕ) : Estimate :=
  if a.T = ⊤ then
    ⟨(Clocks.sum (miss a.Ω a.C ⊤ a.z a.r a.d) S n).toReal,
      1-(Clocks.sum (hit a.Ω a.C ⊤ a.z a.r a.d) S n).toReal⟩
  else if a.T = 0 then ⟨1,1⟩
  else Clock.band S a.Ω a.C a.T.toReal a.z a.r a.d n

theorem prices (a : Probe S) :
    (∀ n, (a.positionsOnly n).valid (emptyProb S a.Ω a.C a.T)) ∧
      Tendsto (fun n => (a.positionsOnly n).width) atTop (nhds 0) := by
  by_cases ht : a.T = ⊤
  · have he (n) : a.positionsOnly n = voidBand S a.Ω a.C ⊤ a.z a.r a.d n := by
      rw [positionsOnly,ite_eq_left ht,voidBand,(Clocks.both a.ok n).1,(Clocks.both a.ok n).2]
    simp only [he,ht]
    exact ⟨void_valid a.ok _,void_limit a.ok _⟩
  by_cases hz : a.T = 0
  · simp [positionsOnly,hz,(zero_time _ _ _).2,Estimate.width,Estimate.valid]
  have hp := ENNReal.toReal_pos hz ht
  have hh := Clock.interval a.ok hp
  rw [ENNReal.ofReal_toReal ht] at hh
  simp only [positionsOnly,ite_eq_right ht,ite_eq_right hz]
  exact hh

theorem read_eq (a : Probe S) :
    (∫ ω, flag a.event ω ∂storm) = 1 - emptyProb S a.Ω a.C a.T ∧
    Tendsto (fun n => (a.positionsOnly n).mid) atTop (nhds (emptyProb S a.Ω a.C a.T)) := by
  refine ⟨hit_mean S a.ok.domain a.ok.target _,?_⟩
  have h := a.prices
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [h.2.eventually (gt_mem_nhds he)] with n hn
  rw [Real.dist_eq]
  exact (midpoint_error (h.1 n).2.1).trans_lt (by
    change (a.positionsOnly n).width < ε at hn; linarith)

theorem by_shell {a b u : Probe S}
    (h₀ : a.Ω = b.Ω) (ht : a.T = b.T) (ho : u.Ω = a.Ω)
    (hu : u.T = a.T) (he : u.C = a.C ∪ b.C) :
    Tendsto (fun n => (u.positionsOnly n).mid -
      (a.positionsOnly n).mid * (b.positionsOnly n).mid) atTop
      (nhds (ProbabilityTheory.covariance (flag a.event) (flag b.event) storm)) := by
  have h := u.read_eq.2.sub (a.read_eq.2.mul b.read_eq.2)
  rw [ho,hu,he,← h₀,← ht] at h
  change Tendsto _ _ (nhds (ProbabilityTheory.covariance (read S a.Ω a.C a.T)
    (read S b.Ω b.C b.T) storm))
  rw [← h₀,← ht,hit_covariance _ a.ok.domain a.ok.target b.ok.target,
    union_formula _ a.ok.domain a.ok.target b.ok.target]
  exact h

end Probe

end RsaFormal.ForceFront.Fluctuation
