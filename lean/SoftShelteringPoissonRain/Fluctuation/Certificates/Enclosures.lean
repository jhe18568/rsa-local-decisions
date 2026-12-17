import SoftShelteringPoissonRain.Fluctuation.Certificates.Search

/-! # Propagating convergent lower prices through three-window reads -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Certified

/-- A quadrature can give lower sums for the two signs. The first
index fixes the order and only the second one refines the integral. -/
def encloses (e b : Estimate) := 0 ≤ e.lo ∧ e.lo ≤ b.lo ∧ b.hi ≤ e.hi ∧ e.hi ≤ 1

def computes (e : ℕ → ℕ → Estimate) (b : ℕ → Estimate) :=
  (∀ n k, encloses (e n k) (b n)) ∧
  ∀ n, Tendsto (fun k => (e n k).width) atTop (nhds (b n).width)

def quotes (e : ℕ → ℕ → Quotes) (q : ℕ → Quotes) :=
  computes (fun n k => (e n k).a) (fun n => (q n).a) ∧
  computes (fun n k => (e n k).b) (fun n => (q n).b) ∧
  computes (fun n k => (e n k).u) (fun n => (q n).u)

def tight (q : Quotes) (η : ℝ) := q.a.width ≤ η ∧ q.b.width ≤ η ∧ q.u.width ≤ η

variable {S : Scene} {Ω C D : Set Pose} {T : ℝ≥0∞} {z : Point} {r d η ε : ℝ}
  {e : ℕ → ℕ → Quotes} {q : ℕ → Quotes}

theorem lower {a b : ℕ → ℕ → ℝ}
    (ha : ∀ n k, a n k ∈ Icc 0 (plus S Ω C T z r d n))
    (hb : ∀ n k, b n k ∈ Icc 0 (minus S Ω C T z r d n))
    (ha' : ∀ n, Tendsto (a n) atTop (nhds (plus S Ω C T z r d n)))
    (hb' : ∀ n, Tendsto (b n) atTop (nhds (minus S Ω C T z r d n))) :
    computes (fun n k => ⟨b n k,1-a n k⟩) (voidBand S Ω C T z r d) :=
  ⟨fun n k => ⟨(hb n k).1,(hb n k).2,sub_le_sub_left (ha n k).2 _,
    sub_le_self _ (ha n k).1⟩,fun n => ((tendsto_const_nhds (x := (1:ℝ))).sub (ha' n)).sub (hb' n)⟩

theorem lower_clock (h : Setup S Ω C z r d) {t : ℝ} (ht : 0 < t) :
    computes (fun n k => ⟨Clock.low S false Ω C t z r d n k,1-Clock.low S true Ω C t z r d n k⟩)
      (voidBand S Ω C (ENNReal.ofReal t) z r d) :=
  lower (fun n k => ⟨ENNReal.toReal_nonneg,Clock.low_le h ht true n k⟩)
    (fun n k => ⟨ENNReal.toReal_nonneg,Clock.low_le h ht false n k⟩)
    (Clock.low_limit h ht true) (Clock.low_limit h ht false)

theorem reliable {n k : ℕ} (h : quotes e q) (hv : (q n).valid S T C D ε)
    (hh : tight (e n k) η) : (e n k).valid S T C D η := by
  have he {r s : Estimate} {x} (h : encloses r s) (hv : s.valid x) : r.valid x :=
    ⟨h.1,⟨h.2.1.trans hv.2.1.1,hv.2.1.2.trans h.2.2.1⟩,h.2.2.2⟩
  exact ⟨he (h.1.1 n k) hv.1,he (h.2.1.1 n k) hv.2.1,he (h.2.2.1 n k) hv.2.2.1,hh⟩

theorem refine_fixed {n : ℕ} (h : quotes e q) (he : ε < η)
    (hv : (q n).valid S T C D ε) :
    ∀ᶠ k in atTop, tight (e n k) η ∧ (e n k).valid S T C D η := by
  obtain ⟨ha,hb,hu⟩ := hv.2.2.2
  filter_upwards [(h.1.2 n).eventually (ge_mem_nhds (ha.trans_lt he)),
    (h.2.1.2 n).eventually (ge_mem_nhds (hb.trans_lt he)),
    (h.2.2.2 n).eventually (ge_mem_nhds (hu.trans_lt he))] with k h₁ h₂ h₃
  exact ⟨⟨h₁,h₂,h₃⟩,reliable h hv ⟨h₁,h₂,h₃⟩⟩

end Certified

end RsaFormal.ForceFront.Fluctuation
