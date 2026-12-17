import SoftShelteringPoissonRain.Fluctuation.Windows.Lower

/-! # All uncounted mass can be charged by four corner allocations -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

theorem affine_le {a b x : ℝ} (h : x ∈ Icc a b) (m c : ℝ) :
    m*x+c ≤ max (m*a+c) (m*b+c) := by
  rcases le_total 0 m with hm|hm
  · exact le_max_of_le_right (add_le_add_left (mul_le_mul_of_nonneg_left h.2 hm) _)
  · exact le_max_of_le_left (add_le_add_left (mul_le_mul_of_nonpos_left h.1 hm) _)

theorem one_edge {a b p : ℝ} (h : p ∈ Icc a b) (s q) :
    matchMass s p q ≤ max (matchMass s a q) (matchMass s b q) := by
  have e (x : ℝ) : matchMass s x q =
      (if s then 2*q-1 else 1-2*q)*x + (if s then 1-q else q) := by
    cases s <;> simp [matchMass] <;> ring
  simp only [e]
  exact affine_le h _ _

def corners (a b : Estimate) (s) :=
  max (max (matchMass s a.lo b.lo) (matchMass s a.lo b.hi))
    (max (matchMass s a.hi b.lo) (matchMass s a.hi b.hi))

theorem four_corners {a b : Estimate} {p q} (ha : p ∈ Icc a.lo a.hi) (hb : q ∈ Icc b.lo b.hi)
    (s) : matchMass s p q ≤ corners a b s := by
  have e (x y) : matchMass s x y = matchMass s y x := by
    cases s <;> simp [matchMass] <;> ring
  have aux (x) : matchMass s x q ≤ max (matchMass s x b.lo) (matchMass s x b.hi) := by
    rw [e _ q,e _ b.lo,e _ b.hi]
    exact one_edge hb s x
  exact (one_edge ha s q).trans (max_le_max (aux _) (aux _))

namespace Probe.Lower

variable {S : Scene} {a b : Probe S} (l : Lower a) (r : Lower b)

def unpaid (s) := corners l.band r.band s - l.credit r s

theorem uncounted (s) : a.leftOver b s ≤ l.unpaid r s := by
  rw [unseparated]
  exact sub_le_sub (four_corners l.range.2.1 r.range.2.1 _) (l.credit_le r s)

def band71 : Estimate := ⟨-(l.unpaid r true)/2,l.unpaid r false/2⟩

theorem bounds71 : cov a.event b.event ∈ Icc (l.band71 r).lo (l.band71 r).hi := by
  obtain ⟨hl,hr⟩ := a.eq71 b
  exact ⟨le_trans (div_le_div_of_nonneg_right (neg_le_neg (l.uncounted r _)) (by norm_num)) hl,
    le_trans hr (div_le_div_of_nonneg_right (l.uncounted r _) (by norm_num))⟩

end Probe.Lower

end RsaFormal.ForceFront.Fluctuation
