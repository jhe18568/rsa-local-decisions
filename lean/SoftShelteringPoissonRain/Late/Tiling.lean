import SoftShelteringPoissonRain.Local.Domain
import SoftShelteringPoissonRain.Late.Dyadic

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Late
open Window Midpoint

open Local

/-- A finite partition is supplied geometrically. Every two poses in a
single cell have intersecting interiors. Empty cells are harmless. -/
structure Tiling (S : Scene) (ι : Type) where
  cell : ι → Set Pose
  borel : ∀ i, MeasurableSet (cell i)
  sub : ∀ i, cell i ⊆ S.F
  cover : ∀ p ∈ S.F, ∃ i, p ∈ cell i
  separate : ∀ {i j p}, p ∈ cell i → p ∈ cell j → i = j
  clique : ∀ i, ∀ p ∈ cell i, ∀ q ∈ cell i, S.collide p q

namespace Tiling

variable {S : Scene} {ι : Type} (G : Tiling S ι) {E t₀ : ℝ}

theorem cell_bound (hE : Ceiling S E) (i : ι) : S.window.μ.real (G.cell i) ≤ E := by
  rcases (G.cell i).eq_empty_or_nonempty with he | ⟨p,hp⟩
  · simpa [he] using hE.1.le
  · exact (measureReal_mono (show G.cell i ⊆ ban S p from fun q hq =>
      G.clique i q hq p hp)).trans (hE.2 _ (G.sub i hp))

variable [Fintype ι]

include G in
theorem count_bound (a : Record Pose) (hc : compatible S.window.C a)
    (hs : ∀ i, (a.2 i).1 ∈ S.F) : a.1 ≤ Fintype.card ι := by
  choose index hi using fun i => G.cover _ (hs i)
  have hh : Function.Injective index := by
    intro i j he
    by_contra hn
    exact hc i j hn (G.clique (index i) _ (hi i) _ (he.symm ▸ hi j))
  simpa using Fintype.card_le_of_injective _ hh

include G in
theorem mean_bound : meanCount S ≤ Fintype.card ι := by
  calc
    _ ≤ ∫ _ : Record Pose, (Fintype.card ι : ℝ) ∂process S.window.spacetime := by
      apply integral_mono_ae (count_int S) (integrable_const _)
      filter_upwards [S.distinct_arrivals,S.raw_support] with a ht hs
      exact Nat.cast_le.mpr (G.count_bound (S.rsa a)
        ((split_greedy S.window.C univ ht (winners S.window.C univ a.2)).mpr rfl).1
        (fun i => (accepted_inside S.window.C hs univ i).1))
    _ = _ := by simp

include G in
theorem domain_bound (hE : Ceiling S E) :
    S.window.μ.real univ ≤ Fintype.card ι * E := by
  have he : (univ : Set Pose) =ᵐ[S.window.μ] ⋃ i, G.cell i := by
    filter_upwards [ae_domain S] with p hp
    exact propext (iff_of_true trivial (mem_iUnion.mpr (G.cover _ hp)))
  rw [measureReal_congr he]
  exact (measureReal_iUnion_fintype_le G.cell).trans
    ((Finset.sum_le_sum (s := Finset.univ) (fun i _ => G.cell_bound hE i)).trans_eq (by simp))

include G in
theorem excluded_bound (hE : Ceiling S E) (ht : 0 < t₀) (he : E*t₀ ≤ 1) :
    t₀^2 * (∫ p, excluded S.window p ∂S.window.μ) ≤ Fintype.card ι := by
  have h := integral_mono_ae
    (bounded_integrable (μ := S.window.μ) (excluded_meas S.window) (excluded_bounds S.window))
    (integrable_const E) ((ae_domain S).mono (fun p hp => hE.2 p hp))
  rw [integral_const,smul_eq_mul] at h
  calc
    _ ≤ t₀^2 * (Fintype.card ι * E * E) := mul_le_mul_of_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_right (G.domain_bound hE) hE.1.le)) (sq_nonneg _)
    _ = Fintype.card ι * (E*t₀)^2 := by ring
    _ ≤ Fintype.card ι := mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (mul_nonneg hE.1.le ht.le) he)

include G in

theorem dyadic_defect (hE : Ceiling S E) (ht : 0 < t₀) (he : E*t₀ ≤ 1)
    {b : ℕ} (hb : 0 < b) :
    (dyadic b t₀ S.T).length = b * (1 + depth t₀ S.T) ∧
    1 - Z S.window (dyadic b t₀ S.T) ≤
      (t₀^2 * (∫ p, excluded S.window p ∂S.window.μ) + 2 * meanCount S) / (8*(b:ℝ)^2) ∧
    (t₀^2 * (∫ p, excluded S.window p ∂S.window.μ) + 2 * meanCount S) / (8*(b:ℝ)^2) ≤
      3 * Fintype.card ι / (8*(b:ℝ)^2) := by
  obtain ⟨hl,hm,hg⟩ := dyadic_mesh ht S.pos hb
  refine ⟨hl,age_defect S hm hg (by positivity),div_le_div_of_nonneg_right ?_ (by positivity)⟩
  linarith [G.excluded_bound hE ht he,G.mean_bound]

end Tiling
end RsaFormal.ForceFront.Late
