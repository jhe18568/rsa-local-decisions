import SoftShelteringPoissonRain.Fluctuation.Checks.Completed

/-! # Expanding the four-corner rule exactly as a sum of unseparated products -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Probe
variable {S : Scene} {a b : Probe S}

theorem geometric {i : Pair} (h : a.radius i.1 + b.radius i.2 < euclid a.z b.z) :
    a.apart b i := by
  refine disjoint_left.mpr fun p hp hq => h.not_ge ?_
  exact (euclid_tri _ p.1.2 _).trans
    (add_le_add ((euclid_sym _ _).trans_le hp) hq)

namespace Lower

variable (l : Lower a) (r : Lower b)

def unpaidMass := 1 - l.total true - l.total false

theorem unpaid_nonneg : 0 ≤ l.unpaidMass := by
  have h := l.range.2.1.1.trans l.range.2.1.2
  change l.total true ≤ 1-l.total false at h
  unfold unpaidMass
  linarith

def known (s : Bool) := ∑ i ∈ (l.paid ×ˢ r.paid).filter (fun i => i ∈ a.close b s),
  l.fee i.1 * r.fee i.2

def pairTotal (s : Bool) :=
  if s then l.total true*r.total true + l.total false*r.total false
  else l.total true*r.total false + l.total false*r.total true

theorem pair_eq (s : Bool) : l.known r s + l.credit r s = l.pairTotal r s := by
  have h (i : Label) (j : Label) :
      (if (i,j) ∈ a.close b s then l.fee i*r.fee j else 0) +
      (if (i,j) ∈ a.separated b s then l.fee i*r.fee j else 0) =
      (if i.1 = true then l.fee i else 0)*(if j.1 = s then r.fee j else 0) +
      (if i.1 = false then l.fee i else 0)*(if j.1 = !s then r.fee j else 0) := by
    simp only [close,separated,signs,sign,mem_ofPred_eq]
    by_cases he : a.apart b (i,j) <;>
      rcases i with ⟨_|_,m⟩ <;> rcases j with ⟨_|_,n⟩ <;> cases s <;> simp [he]
  have he : l.pairTotal r s =
      l.total true*r.total s + l.total false*r.total (!s) := by cases s <;> rfl
  rw [known,credit,pairs,Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib,
    Finset.sum_product,he]
  simp only [h,total,Finset.sum_filter,Finset.sum_mul,Finset.mul_sum,Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm

def partner (s i : Bool) := if s then i else !i

def extra (s i j : Bool) :=
  l.unpaidMass*r.total (partner s i) + r.unpaidMass*l.total (partner s j) +
    (if partner s i = j then l.unpaidMass*r.unpaidMass else 0)

def allFour (s : Bool) :=
  max (max (l.extra r s false false) (l.extra r s false true))
    (max (l.extra r s true false) (l.extra r s true true))

theorem allocation (s i j : Bool) :
    matchMass s (if i then l.band.hi else l.band.lo) (if j then r.band.hi else r.band.lo) =
      l.pairTotal r s + l.extra r s i j := by
  cases s <;> cases i <;> cases j <;> simp [matchMass,band,pairTotal,extra,partner,unpaidMass] <;> ring

theorem unpaid_eq (s) : l.unpaid r s = l.known r s + l.allFour r s := by
  have h : corners l.band r.band s = l.pairTotal r s + l.allFour r s := by
    rw [allFour,add_max,add_max,add_max,← allocation,← allocation,← allocation,← allocation]
    rfl
  rw [unpaid,h,← pair_eq]
  ring

/-- The unknown-by-unknown charge appears once. -/
theorem exact_corners : cov a.event b.event ∈ Icc
    (-min (1/4) ((l.known r true + l.allFour r true)/2))
    (min (1/4) ((l.known r false + l.allFour r false)/2)) := by
  have he := l.bounds71 r
  have hw := abs_le.mp (cov_quarter a.event b.meas)
  rw [← unpaid_eq,← unpaid_eq]
  have h : -(l.unpaid r true)/2 ≤ cov a.event b.event := he.1
  rw [neg_div] at h
  exact ⟨neg_le.mp (le_min (neg_le.mp hw.1) (neg_le.mp h)),le_min hw.2 he.2⟩

end Lower
end Probe

end RsaFormal.ForceFront.Fluctuation
