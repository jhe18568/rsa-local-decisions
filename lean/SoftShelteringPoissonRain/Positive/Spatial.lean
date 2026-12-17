import SoftShelteringPoissonRain.Positive.Build

/-! # Time elimination for both chronological sums at saturation -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Clocks
variable {m : ℕ} {Q : Task} {S : Scene} {l : List ℕ}

def join (a : vector m) (u : Vec m) : RowT m := fun i => (a i,u i)

theorem join_meas (m) : Measurable (fun z : vector m × Vec m => join z.1 z.2) :=
  (MeasurableEquiv.arrowProdEquivProdArrow Pose ℝ (Fin m)).symm.measurable

theorem split_integral {f : RowT m → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂iidArray base m) = ∫⁻ a, ∫⁻ u, f (join a u)
      ∂iidArray times m ∂iidArray poseMeasure m := by
  have hm := hf.comp (join_meas m)
  exact ((split_row m).lintegral_comp hm).trans (lintegral_prod _ hm.aemeasurable)

def timeMass (Q : Task) (S : Scene) (l : List ℕ) (a : vector (Task.size l)) :=
  ∫⁻ t, Task.term S l Q (join a t) ∂iidArray times (Task.size l)

def orderedMass (Q : Task) (S : Scene) (l : List ℕ) (a : vector (Task.size l))
    (σ : Order (Task.size l)) :=
  ∫⁻ t in simplex σ, Task.term S l Q (join a t) ∂iidArray times (Task.size l)

def spatial (Q : Task) (S : Scene) (l : List ℕ) (a : vector (Task.size l)) :=
  ∑ σ : Order (Task.size l), (build S l (fun _ => Q) a σ.symm).answer

theorem term_meas (hb : Q.Borel) (S : Scene) (l : List ℕ) :
    Measurable (Task.term S l Q) := hb.const.term S l measurable_id

theorem time_meas (hb : Q.Borel) (S : Scene) (l : List ℕ) :
    Measurable (timeMass Q S l) := ((term_meas hb S l).comp (join_meas _)).lintegral_prod_right'

theorem total_time (hb : Q.Borel) (S : Scene) (l : List ℕ) :
    Q.total S l = ∫⁻ a, timeMass Q S l a ∂iidArray poseMeasure (Task.size l) :=
  split_integral (term_meas hb S l)

theorem time_eq (hb : Q.Borel) (S : Scene) (l : List ℕ) (a : vector (Task.size l)) :
    timeMass Q S l a = ∑ σ, orderedMass Q S l a σ :=
  partition_times (f := fun t => Task.term S l Q (join a t)) (((term_meas hb S l).comp
    (join_meas _)).comp (f := Prod.mk a) measurable_prodMk_left)

theorem form_eq (h : OrderedTask (fun _ : Vec (Task.size l) => Q))
    (S : Scene) (a : vector (Task.size l)) (σ : Order (Task.size l)) :
    orderedMass Q S l a σ =
      ∫⁻ u, (build S l (fun _ => Q) a σ.symm).run u ∂iidArray times (Task.size l) := by
  have hm : Measurable (fun t => Task.term S l Q (join a t)) :=
    ((term_meas h.borel S l).comp (join_meas _)).comp
      (f := Prod.mk a) measurable_prodMk_left
  refine ((order_preserving σ).lintegral_comp hm).symm.trans (lintegral_congr_ae ?_)
  exact (positive_ae _).mono fun u hu => build_eval h S l a σ.symm hu

/-- Only on a null set of spatial tables could a positive sector have
zero rate in a gap. The finite bound here came from real prefix events. -/
theorem spatial_ae (hv : Q.Valid) (h : OrderedTask (fun _ : Vec (Task.size l) => Q)) (S : Scene) :
    timeMass Q S l =ᵐ[iidArray poseMeasure (Task.size l)] spatial Q S l := by
  have hf := Task.total_finite hv h.borel S l
  rw [total_time h.borel] at hf
  filter_upwards [ae_lt_top (time_meas h.borel S l) hf] with a ha
  rw [time_eq h.borel] at ha ⊢
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hi := (ENNReal.sum_lt_top.mp ha σ hσ).ne
  rw [form_eq h] at hi ⊢
  exact Form.output (build_nn S l a σ.symm) hi

theorem spatial_meas (hv : Q.Valid) (h : OrderedTask (fun _ : Vec (Task.size l) => Q)) (S : Scene) :
    AEMeasurable (spatial Q S l) (iidArray poseMeasure (Task.size l)) :=
  (time_meas h.borel S l).aemeasurable.congr (spatial_ae hv h S)

def sum (Q : Task) (S : Scene) (n : ℕ) :=
  ∑ l ∈ Task.choices n, ∫⁻ a, spatial Q S l a ∂iidArray poseMeasure (Task.size l)

theorem eliminate (hv : Q.Valid) (h : ∀ m, OrderedTask (fun _ : Vec m => Q))
    (S : Scene) (n) : Q.mass S n = sum Q S n := by
  rw [Task.expansion hv (h 0).borel]
  exact Finset.sum_congr rfl fun l _ => (total_time (h 0).borel S l).trans
    (lintegral_congr_ae (spatial_ae hv (h _) S))

theorem both {Ω C z r d} (h : Setup S Ω C z r d) (n) :
    plus S Ω C ⊤ z r d n = (sum (hit Ω C ⊤ z r d) S n).toReal ∧
    minus S Ω C ⊤ z r d n = (sum (miss Ω C ⊤ z r d) S n).toReal :=
  ⟨congrArg ENNReal.toReal (eliminate (hit_valid h.subset _ _ _ _)
    (root_hit h.domain h.target _ _ _) S n),
    congrArg ENNReal.toReal (eliminate (miss_valid _ _ _ _ _ _)
      (root_miss h.domain h.target _ _ _) S n)⟩

end Clocks

end RsaFormal.ForceFront.Positive
