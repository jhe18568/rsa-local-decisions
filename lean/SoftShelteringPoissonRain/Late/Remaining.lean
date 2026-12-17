import SoftShelteringPoissonRain.Late.Uniform

/-! # Ordinary mean residual competition, and the whole-window alternative -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Late
open Window Midpoint

open Local Targets
namespace Tiling
variable {S : Scene} {ι : Type} [Fintype ι] (G : Tiling S ι)
variable {i j : ι} {n r D : ℕ} {R A : Finset ι} {v : ℝ}

/-- Observe a different part of each cell on the ordinary full process. -/
def parts (B : Set Pose) (hB : MeasurableSet B) : Targets S ι where
  cell i := B ∩ G.cell i
  side _ := univ
  borel i := hB.inter (G.borel i)
  side_meas _ := MeasurableSet.univ
  separate := fun hp hq => G.separate hp.2 hq.2
  clique i _ hp _ hq := G.clique i _ hp.2 _ hq.2

/-- Ordinary, unconditional mean of the mass still legal in B at time t.
One can drop every zero-volume term, since γ 0 t = 0. -/
theorem remaining (B : Set Pose) (hB : MeasurableSet B) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ S.T) :
    (∫ a, S.window.μ.real {p ∈ B | (p,t) ∈ hole S.window.C univ (S.rsa a)} ∂law S) ≤
    ∑ i, γ (S.window.μ.real (B ∩ G.cell i)) t := by
  let L := G.parts B hB
  have he (a : Rain) : S.window.μ.real {p ∈ B | (p,t) ∈ hole S.window.C univ (S.rsa a)}
      = ∑ i, L.m i t a := by
    have ha : {p ∈ B | (p,t) ∈ hole S.window.C univ (S.rsa a)} =ᵐ[S.window.μ]
        ⋃ i, L.legal i t a := by
      filter_upwards [ae_domain S] with p hp
      apply propext
      obtain ⟨i,hi⟩ := G.cover _ hp
      refine ⟨fun h => mem_iUnion.mpr ⟨i,⟨h.1,hi⟩,h.2⟩,?_⟩
      intro h
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact ⟨hj.1.1,hj.2⟩
    rw [measureReal_congr ha]
    exact measureReal_iUnion_fintype (f := fun i => L.legal i t a)
      (fun _ _ hn => Set.disjoint_left.mpr fun _ hi hj => hn (L.separate hi.1 hj.1))
      (fun i => (L.legal_meas i).preimage (measurable_prodMk_left (x := (t,a))))
  have hi (i : ι) (_ : i ∈ (Finset.univ : Finset ι)) : Integrable (L.m i t) (law S) := by
    have hm := (L.m_meas i).comp (measurable_prodMk_left (x := t))
    simp only [Function.comp_def] at hm
    exact bounded_integrable hm (fun a => ⟨L.m_nn i t a,L.m_le i t a⟩)
  simp_rw [he]
  rw [integral_finsetSum (f := fun i => L.m i t) _ hi]
  exact Finset.sum_le_sum fun i _ => L.mean_available i le_rfl ht hu

theorem remaining_degree (p : Pose) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ S.T) :
    (∫ a, S.window.μ.real {q ∈ ban S p | (q,t) ∈ hole S.window.C univ (S.rsa a)} ∂law S) ≤
      ∑ i, γ (S.window.μ.real (ban S p ∩ G.cell i)) t :=
  G.remaining _ (ban_meas S p) ht hu

include G in
/-- Without a spatial cut the same time rule is still valid, but the
cardinality here counts all cells of the domain. -/
theorem whole_domain {f : Test} (hf : UnitTest f) {E t₀ : ℝ} (hE : Ceiling S E)
    (ht : 0 < t₀) (he : E*t₀ ≤ 1) {b : ℕ} (hb : 0 < b) :
    |approx S (dyadic b t₀ S.T) f - P S f| ≤ 3 * Fintype.card ι / (8*(b:ℝ)^2) := by
  have hm := (dyadic_mesh ht S.pos hb).2.1
  have hz := G.dyadic_defect hE ht he hb
  exact (hf.test_gap S hm).2.2.trans (hz.2.1.trans hz.2.2)

end Tiling
end RsaFormal.ForceFront.Late
