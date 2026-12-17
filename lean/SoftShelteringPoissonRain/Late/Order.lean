import SoftShelteringPoissonRain.Late.Density

/-! # Ordered success times cost a factorial for distinct targets -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Late
open Window Midpoint

open Targets Local
variable {v u : ℝ} {n : ℕ}

def decreasing (n : ℕ) := {x : Fin n → ℝ | StrictAnti x}

theorem decreasing_meas (n : ℕ) : MeasurableSet (decreasing n) := by
  have he : decreasing n = ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j),
      {x : Fin n → ℝ | x j < x i} := by
    ext x
    simp only [mem_iInter,mem_ofPred_eq,decreasing]
    exact ⟨fun h i j => @h i j, fun h _ _ => h _ _⟩
  rw [he]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)

/-- Coordinate permutations of the strictly decreasing simplex are disjoint.
No assumption about atoms is needed for this direction. -/
theorem simplex_bound (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) :
    (iidArray μ n).real (decreasing n) ≤ μ.real univ ^ n / n.factorial := by
  let g (e : Equiv.Perm (Fin n)) (x : Fin n → ℝ) := fun j => x (e j)
  let D (e : Equiv.Perm (Fin n)) := g e ⁻¹' decreasing n
  have hm (e : Equiv.Perm (Fin n)) : MeasurePreserving (g e) (iidArray μ n) (iidArray μ n) := by
    have he : (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e.symm : (Fin n → ℝ) → _) = g e := by
      funext x j
      simp only [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply,eq_rec_constant,
        Equiv.symm_symm,g]
    rw [← he]
    exact measurePreserving_piCongrLeft (fun _ => μ) e.symm
  have hd : Pairwise (Function.onFun Disjoint D) := by
    intro e f hn
    apply Set.disjoint_left.mpr
    intro x hx hy
    change StrictAnti (g e x) at hx
    change StrictAnti (g f x) at hy
    have h : StrictMono (fun i => e.symm (f i)) := by
      intro i j hij
      apply hx.lt_iff_gt.mp
      simpa [g] using hy hij
    apply hn
    apply Equiv.ext
    intro i
    have he := congrFun h.eq_id i
    exact ((e.symm_apply_eq).mp he).symm
  have hs (e) : MeasurableSet (D e) := (decreasing_meas n).preimage (hm e).measurable
  have he (e) : (iidArray μ n).real (D e) = (iidArray μ n).real (decreasing n) :=
    congrArg ENNReal.toReal ((hm e).measure_preimage (decreasing_meas n).nullMeasurableSet)
  have h := measureReal_mono (μ := iidArray μ n) (subset_univ (⋃ e, D e))
  rw [measureReal_iUnion_fintype hd hs] at h
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,
    iidArray,measureReal_def,Measure.pi_univ,Finset.prod_const,ENNReal.toReal_pow] at h
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact h

namespace Targets

variable {S : Scene} (L : Targets S (Fin n))

def ordered (u : ℝ) := {a : Rain | L.stamp u a ∈ decreasing n ∧ ∀ i, L.found i u a}

theorem ordered_meas (u : ℝ) : MeasurableSet (L.ordered u) :=
  ((decreasing_meas _).preimage (L.stamp_meas.comp (measurable_prodMk_left (x := u)))).inter
    (L.complete_meas u)

theorem ordered_bound (hv : 0 ≤ v) (hc : ∀ i, S.window.μ.real (L.cell i) ≤ v)
    (hu₀ : 0 ≤ u) (hu : u ≤ S.T) :
    (law S).real (L.ordered u) ≤ H v u ^ n / (n.factorial : ℝ) := by
  have he := L.joint_bound hv hc hu₀ hu (decreasing n)
  rw [L.joint_apply _ (decreasing_meas n)] at he
  have h := (ENNReal.toReal_mono (measure_ne_top _ _) he).trans (simplex_bound (clock v u) n)
  rwa [measureReal_def,clock_mass hv hu₀,ENNReal.toReal_ofReal (H_nn hv hu₀)] at h

end Targets
end RsaFormal.ForceFront.Late
