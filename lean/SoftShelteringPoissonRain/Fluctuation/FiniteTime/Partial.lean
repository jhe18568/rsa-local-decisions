import SoftShelteringPoissonRain.Fluctuation.FiniteTime.Polynomial

/-! # Monotone convergence inside the spatial integrals at each fixed label budget -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Clock
open Clocks

def terms (Q : ℝ → Task) (S : Scene) (t : ℝ) (l : List ℕ) (k : ℕ)
    (a : vector (Task.size l)) := ∑ σ, approx (compile Q S l a σ) t k

def poly (Q : ℝ → Task) (S : Scene) (t : ℝ) (n k : ℕ) :=
  ∑ l ∈ Task.choices n, ∫⁻ a, terms Q S t l k a ∂iidArray poseMeasure (Task.size l)

variable {Q : ℝ → Task} {t : ℝ}

theorem terms_meas (h : ∀ m, OrderedTask (family Q m)) (S t l k) :
    Measurable (terms Q S t l k) :=
  Finset.measurable_fun_sum _ fun σ _ => (compile_joint h S l σ).price _ _

theorem terms_le (ht : 0 ≤ t) (Q S l k a) : terms Q S t l k a ≤ spatial Q S t l a :=
  Finset.sum_le_sum fun _ _ => approx_lower (compile_nn _ _ _ _ _) ht _

theorem terms_limit (Q S t l a) :
    Tendsto (fun k => terms Q S t l k a) atTop (nhds (spatial Q S t l a)) :=
  tendsto_finsetSum _ fun _ _ => approx_limit _ _

theorem poly_le (ht : 0 ≤ t) (Q S n k) : poly Q S t n k ≤ total Q S t n :=
  Finset.sum_le_sum fun _ _ => lintegral_mono (terms_le ht _ _ _ _)

theorem poly_mono (ht : 0 ≤ t) (Q S n) : Monotone (poly Q S t n) := by
  intro i j hij
  exact Finset.sum_le_sum fun _ _ => lintegral_mono fun _ =>
    Finset.sum_le_sum fun _ _ => approx_mono (compile_nn _ _ _ _ _) ht hij

theorem poly_limit (hv : (Q t).Valid) (hb : (Q t).Borel) (hc : boundedAt (Q t) t)
    (h : ∀ m, OrderedTask (family Q m)) (ht : 0 < t) (S n) :
    Tendsto (poly Q S t n) atTop (nhds ((Q t).mass S n)) := by
  rw [← eliminate hv hb hc h ht]
  refine tendsto_finsetSum _ fun l _ => ?_
  have hf := Task.total_finite hv hb S l
  rw [total_time hb,← spatial_eq hb hc h ht] at hf
  exact tendsto_lintegral_of_dominated_convergence (spatial Q S t l)
    (terms_meas h S t l) (fun k => Eventually.of_forall (terms_le ht.le Q S l k)) hf
    (Eventually.of_forall (terms_limit Q S t l))

end Clock

end RsaFormal.ForceFront.Fluctuation
