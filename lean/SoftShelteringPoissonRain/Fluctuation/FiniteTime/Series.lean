import SoftShelteringPoissonRain.Fluctuation.FiniteTime.Deadline

/-! # Exact finite-age matrix entries inside the original positive prefix integrals -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Clock
open Clocks

variable {S : Scene} {Ω C : Set Pose} {t : ℝ} {z : Point} {r d : ℝ} {Q : ℝ → Task}

theorem ordered_eq (hb : (Q t).Borel) (hc : boundedAt (Q t) t)
    (h : ∀ m, OrderedTask (family Q m)) (ht : 0 < t) (S : Scene)
    (l : List ℕ) (a : vector (Task.size l)) (σ : Order (Task.size l)) :
    orderedMass (Q t) S l a σ = value (compile Q S l a σ) t := by
  have hf : Measurable (fun u => Task.term S l (Q t) (Clocks.join a u)) :=
    ((term_meas hb S l).comp (join_meas _)).comp
      (f := Prod.mk a) measurable_prodMk_left
  rw [orderedMass,← (order_preserving σ).lintegral_comp hf,
    ← exact_value (compile_nn _ _ _ _ _) ht,← lintegral_indicator (domain_meas _ _)]
  apply lintegral_congr_ae
  filter_upwards [positive_ae _] with u hu
  by_cases he : u ∈ domain (Task.size l) t
  · rw [indicator_of_mem he]
    exact eval h _ _ _ _ u hu he
  · rw [indicator_of_notMem he]
    exact by_contra fun hn => he (finish_lt a σ u hb hc ht hn)

def spatial (Q : ℝ → Task) (S : Scene) (t : ℝ) (l : List ℕ) (a : vector (Task.size l)) :=
  ∑ σ, value (compile Q S l a σ) t

def total (Q : ℝ → Task) (S : Scene) (t : ℝ) (n : ℕ) :=
  ∑ l ∈ Task.choices n, ∫⁻ a, spatial Q S t l a ∂iidArray poseMeasure (Task.size l)

theorem spatial_eq (hb : (Q t).Borel) (hc : boundedAt (Q t) t)
    (h : ∀ m, OrderedTask (family Q m)) (ht : 0 < t) (S l) :
    spatial Q S t l = timeMass (Q t) S l := by
  ext a
  rw [time_eq hb,spatial]
  exact Finset.sum_congr rfl fun _ _ => (ordered_eq hb hc h ht _ _ _ _).symm

theorem eliminate (hv : (Q t).Valid) (hb : (Q t).Borel) (hc : boundedAt (Q t) t)
    (h : ∀ m, OrderedTask (family Q m)) (ht : 0 < t) (S n) :
    total Q S t n = (Q t).mass S n := by
  rw [total,Task.expansion hv hb]
  exact Finset.sum_congr rfl fun l _ => by rw [spatial_eq hb hc h ht,total_time hb]

theorem both (h : Setup S Ω C z r d) (ht : 0 < t) (n : ℕ) :
    plus S Ω C (ENNReal.ofReal t) z r d n = (total (query true Ω C z r d) S t n).toReal ∧
    minus S Ω C (ENNReal.ofReal t) z r d n = (total (query false Ω C z r d) S t n).toReal :=
  ⟨congrArg ENNReal.toReal (eliminate (Q := query true Ω C z r d) (t := t) (hit_valid h.subset _ _ _ _)
    (hit_borel h.domain h.target _ _ _ _) (query_bounded true Ω C z r d ht)
    (ordered h.domain h.target true z r d) ht S n).symm,
   congrArg ENNReal.toReal (eliminate (Q := query false Ω C z r d) (t := t) (miss_valid _ _ _ _ _ _)
    (miss_borel h.domain h.target _ _ _ _) (query_bounded false Ω C z r d ht)
    (ordered h.domain h.target false z r d) ht S n).symm⟩

end Clock

end RsaFormal.ForceFront.Fluctuation
