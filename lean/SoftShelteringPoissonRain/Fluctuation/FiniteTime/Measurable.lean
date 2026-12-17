import SoftShelteringPoissonRain.Fluctuation.FiniteTime.Lower

/-! # Borel dependence of charges and the variable set of pending rows -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Clock
open Clocks

variable {E : Type} [MeasurableSpace E] {m k : ℕ}

structure Table (F : E → Form m) : Prop where
  active : Measurable fun x => (F x).live
  base : ∀ i, Measurable fun x => (F x).p i
  diff : ∀ j i, Measurable fun x => (F x).d j i
  rows : Measurable fun x => (F x).J

namespace Table

variable {F G : E → Form m}

theorem dead : Table (fun _ : E => Form.dead m) :=
  ⟨measurable_const,fun _ => measurable_const,fun _ _ => measurable_const,measurable_const⟩

theorem start {p : E → Vec m} (hp : ∀ i, Measurable fun x => p x i) :
    Table (fun e => Form.start (p e)) :=
  ⟨measurable_const,hp,fun _ _ => measurable_const,measurable_const⟩

theorem branch {P : E → Prop} [∀ e, Decidable (P e)] (h : Measurable P) (hf : Table F) (hg : Table G) :
    Table (fun e => if P e then F e else G e) := by
  constructor
  · simpa only [apply_ite Form.live] using Measurable.ite h.setOf hf.active hg.active
  · intro i
    simp only [apply_ite Form.p,ite_apply]
    exact Measurable.ite h.setOf (hf.base i) (hg.base i)
  · intro j i
    simp only [apply_ite Form.d,ite_apply]
    exact Measurable.ite h.setOf (hf.diff j i) (hg.diff j i)
  · simp only [apply_ite Form.J]
    exact Measurable.ite h.setOf hf.rows hg.rows

theorem charge (hf : Table F) {p : E → Vec m} (hp : ∀ i, Measurable fun x => p x i) :
    Table (fun e => (F e).charge (p e)) :=
  ⟨hf.active,fun i => (hp i).add (hf.base i),hf.diff,hf.rows⟩

theorem require (hf : Table F) {p : E → Vec m} (hp : ∀ i, Measurable fun x => p x i) :
    Table (fun e => (F e).require (p e)) := by
  have he : Measurable (fun e => (F e).freshId) :=
    (measurable_of_countable (fun J : Rows => J.sup id + 1)).comp hf.rows
  refine ⟨hf.active,hf.base,?_,(measurable_of_countable
    (fun z : ℕ × Rows => insert z.1 z.2)).comp (he.prodMk hf.rows)⟩
  intro j i
  have ha (e) : ((F e).require (p e)).d j i =
      if j = (F e).freshId then p e i else (F e).d j i := by
    by_cases h : j = (F e).freshId <;> simp [Form.require,h,Function.update_of_ne]
  simp only [ha]
  exact Measurable.ite (measurableSet_eq_fun measurable_const he) (hp _) (hf.diff _ _)

end Table

def Region (A : E → Vec m → Sky) := Measurable (fun z : E × Atom => z.2 ∈ A z.1 1)

namespace Region

variable {A : E → Vec m → Sky}

theorem volume_meas (h : Region A) (t : ℝ) :
    Measurable (fun e => poseMeasure {p | (p,t) ∈ A e 1}) := by
  have hm : MeasurableSet {z : E × Pose | (z.2,t) ∈ A z.1 1} :=
    ((show Measurable _ from h).comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))).setOf
  exact measurable_measure_prodMk_left hm

theorem coef (h : Region A) (i) : Measurable fun e => coefficients (A e) i :=
  (h.volume_meas (left (1 : Vec m) i)).ennreal_toReal

theorem valid (h : Region A) : Measurable (fun e => payable (A e)) :=
  (measurableSet_eq_fun (h.volume_meas (finish (1 : Vec m))) measurable_const).mem.and
    (Measurable.forall fun i =>
      (measurableSet_eq_fun (h.volume_meas (left (1 : Vec m) i)) measurable_const).mem.not)

end Region
end Clock

end RsaFormal.ForceFront.Fluctuation
