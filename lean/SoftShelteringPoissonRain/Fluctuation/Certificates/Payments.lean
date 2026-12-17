import SoftShelteringPoissonRain.Fluctuation.Certificates.Corners

/-! # Exact labels, lower prices and their uncounted mass -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Probe

variable {S : Scene} {a : Probe S} {s : Bool}

def Lower.base (a : Probe S) (n : ℕ) : Lower a :=
  ⟨Finset.univ ×ˢ Finset.range (n+1),a.weight,fun _ _ => ⟨measureReal_nonneg,le_rfl⟩⟩

theorem by_sign (f : Label → ℝ) (n s) :
    (∑ i ∈ (Finset.univ ×ˢ Finset.range (n+1)).filter (fun i : Label => i.1 = s), f i) =
      ∑ i ∈ Finset.range (n+1), f (s,i) := by
  rw [Finset.sum_filter,Finset.sum_product,Finset.sum_comm]
  simp

theorem collected (a : Probe S) (n s) :
    (Lower.base a n).total s = ((a.task s).mass S n).toReal := by
  change (∑ i ∈ (Finset.univ ×ˢ Finset.range (n+1)).filter (fun i : Label => i.1 = s),
    a.weight i) = _
  rw [by_sign]
  induction n with
  | zero => simp [weight_zero]
  | succ n ih => rw [Finset.sum_range_succ,ih,weight_succ]; ring

theorem tail_gap (a : Probe S) (n) :
    (Lower.base a n).unpaidMass = gap S a.Ω a.C a.T a.z a.r a.d n := by
  rw [Lower.unpaidMass,collected,collected]; rfl

theorem lower_interval (a : Probe S) (n : ℕ) :
    emptyProb S a.Ω a.C a.T ∈ Icc (1-(Lower.base a n).band.hi)
      (1 - (Lower.base a n).band.lo) := by
  have h := (Lower.base a n).range.2.1
  have he : storm.real a.event + emptyProb S a.Ω a.C a.T = 1 :=
    prob_sum _ a.ok.domain a.ok.target _
  constructor <;> linarith only [h.1,h.2,he]

theorem clock_credit {Ω C z r d t} (h : Setup S Ω C z r d) (ht : 0 < t) (k n s) :
    (Clock.counted h ht k n).total s = Clock.low S s Ω C t z r d n k :=
  (by_sign (Clock.fee S Ω C t z r d k) n s).trans (Clock.collected _ _ _ _ _ _ _ _ _ _)

theorem clock_gap {Ω C z r d t} (h : Setup S Ω C z r d) (ht : 0 < t) :
    Tendsto (fun n => (Clock.counted h ht n n).unpaidMass) atTop (nhds 0) := by
  simp only [Lower.unpaidMass,clock_credit]
  exact (Clock.interval h ht).2

end Probe

end RsaFormal.ForceFront.Fluctuation
