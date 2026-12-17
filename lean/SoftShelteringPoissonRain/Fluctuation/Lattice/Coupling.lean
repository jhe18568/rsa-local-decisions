import SoftShelteringPoissonRain.Fluctuation.Lattice.Late

/-! # The early and late alternatives on one common rain, at every horizon -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Grid

def combined (S : Scene) (d t : ℝ) (j : ℕ) :=
  lateCost (risk S d t).toReal j + (2*(j:ℝ)+1)^2 * pathCost (d^2*t) j

variable {S : Scene} {z : Point} {d t : ℝ} {j k : ℕ} {T : ℝ≥0∞} {ω : Sample}

theorem dichotomy (hd : 0 < d) (hr : enclosing S (d/2))
    (hw : RegularRain S univ (raw ω)) (hs : raw ω ⊆ space plane)
    (ht : reliable S z d t (raw ω)) (h : disagree S z d (2*(k+1)) T (raw ω)) :
    ω ∈ late S z d t k ∪ ⋃ i ∈ sites (k+1), early z d t i k := by
  obtain ⟨m,hm,x,hx,h₀,_⟩ := h.trail hd hr hw.1 hs
  by_cases hv : ∀ l ≤ k, t ≤ (x l).2
  · exact .inl (hx.late h₀ hs hd ht (by omega) (by omega) hv)
  push Not at hv
  obtain ⟨l,hl,hv⟩ := hv
  have he := hx.depth h₀ (show l ≤ m by omega)
  refine .inr (mem_iUnion₂.mpr ⟨loc z d (x l),mem_sites.mpr (by omega),?_⟩)
  exact (hx.drop (k := l) (by omega)).early (survivors _ _ _ _ _) hs hw.2.2 hd (by omega) hv

/-- The exceptional set can be taken independently of the horizon T. -/
theorem simultaneous (hd : 0 < d) (hr : enclosing S (d/2)) (z t) :
    ∀ᵐ ω ∂storm, ∀ (k : ℕ) (T : ℝ≥0∞), disagree S z d (2*(k+1)) T (raw ω) →
      ω ∈ late S z d t k ∪ ⋃ i ∈ sites (k+1), early z d t i k := by
  filter_upwards [regular S MeasurableSet.univ,plane_support,reliable_ae hd hr z t] with ω h hp ht
  exact fun _ _ => dichotomy hd hr h hp ht

theorem all_error (hd : 0 < d) (hr : enclosing S (d/2)) (ht : 0 ≤ t) (z)
    (hj : 1 ≤ j) (T : ℝ≥0∞) : errorProb S z d (2*j) T ≤ combined S d t j := by
  obtain _|k := j
  · omega
  exact (real_mono_ae ((simultaneous hd hr z t).mono fun _ h => h k T)).trans
    ((measureReal_union_le _ _).trans
      (add_le_add (late_bound S z hd t k) (all_early hd ht z (k+1) k)))

end Grid

end RsaFormal.ForceFront.Fluctuation
