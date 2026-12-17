import SoftShelteringPoissonRain.Positive.Disjoint

/-! # The chronological prefix density and the price of a nonempty branch -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Task
variable {Q : Task} {S : Scene} {X : Sky} {k : ℕ} {x : RowT (k+1)}
    {R : Task → Sky → Prop} {B : RowT (k+1) → Sky → Prop}

def branch (Q : Task) (S : Scene) (R : Task → Sky → Prop) (k : ℕ) (X : Sky) :=
  ∃ x : RowT (k+1), range x ⊆ X ∧ Q.legal S x ∧ Q.gain S x X ∧ R (Q.next S x) X

theorem branch_meas (hb : Q.Borel)
    (hm : Measurable (fun z : RowT (k+1) × Sample => R (Q.next S z.1) (raw z.2))) :
    Measurable (fun ω => Q.branch S R k (raw ω)) :=
  exists_row (P := fun x X => Q.legal S x ∧ Q.gain S x X ∧ R (Q.next S x) X)
    ((hb.const.legal S measurable_fst).and ((hb.const.gain S measurable_fst measurable_snd).and hm))

def sound (S : Scene) (R : Task → Sky → Prop) :=
  ∀ ⦃Q : Task⦄, Q.Valid → ∀ ⦃X⦄, Causal S X → Distinct X → R Q X → Q.pass S X

theorem sound_pass (S : Scene) : sound S (fun Q => Q.pass S) :=
  fun _ _ _ _ _ h => h

theorem sound_cert (S : Scene) (n : ℕ) : sound S (fun Q => Q.cert S n) :=
  fun _ hv _ hx hd h => cert_pass hv hx hd h

theorem insertion (hv : Q.Valid) (hb : Q.Borel) (hr : supportedBy R) (hs : sound S R)
    (hm : Measurable (fun z : RowT (k+1) × Sample => R (Q.next S z.1) (raw z.2)))
    (ht : Measurable (fun z : RowT (k+1) × Sample => B z.1 (raw z.2)))
    (hi : ∀ x, Q.legal S x → ∀ X, B x (range x ∪ X) ↔ B x X) :
    storm {ω | ∃ x, range x ⊆ raw ω ∧ Q.legal S x ∧ B x (raw ω) ∧ R (Q.next S x) (raw ω)} =
      ∫⁻ x, if Q.legal S x then storm {ω | B x (raw ω) ∧ R (Q.next S x) (raw ω)}
        else 0 ∂iidArray base (k+1) := by
  let P := fun x X => Q.legal S x ∧ B x X ∧ R (Q.next S x) X
  have hp : Measurable (fun z : RowT (k+1) × Sample => P z.1 (raw z.2)) :=
    (hb.const.legal S measurable_fst).and (ht.and hm)
  have hu (X) (h : RegularRain S univ X) x y (hx : range x ⊆ X) (hy : range y ⊆ X)
      (px : P x X) (py : P y X) : x = y :=
    unique_first h.2.1 px.1 py.1
      ((first_iff hv h.1 h.2.1 hx px.1).mpr (hs (next_valid _ _ _) h.1 h.2.1 px.2.2))
      ((first_iff hv h.1 h.2.1 hy py.1).mpr (hs (next_valid _ _ _) h.1 h.2.1 py.2.2))
  refine (tuples (G := RegularRain S univ) (regular_meas S MeasurableSet.univ).mem
    (regular S MeasurableSet.univ) hp (fun _ _ h => h.1.inj) hu).trans ?_
  apply lintegral_congr
  intro x
  by_cases hl : Q.legal S x
  · simp only [P,hl,true_and,ite_true,hi x hl,skip_labels hr hl]
  · simp [P,hl]

/-- Density on arbitrary measurable subsets of the chronological simplex.
The statement counts each row exactly once even if other poses in V can
be accepted after the final time of the row. -/
theorem prefix_density (hv : Q.Valid) (hb : Q.Borel) (S : Scene)
    {B : Set (RowT (k+1))} (ht : MeasurableSet B) :
    storm {ω | ∃ x ∈ B, Q.legal S x ∧ Q.first S x (raw ω)} =
      ∫⁻ x in B, if Q.legal S x then (Q.next S x).H S else 0 ∂iidArray base (k+1) := by
  have he := insertion (k := k) (B := fun x _ => x ∈ B) hv hb (pass_support S) (sound_pass S)
    ((hb.const.next S measurable_fst).pass S measurable_snd)
    (ht.mem.comp measurable_fst) (fun _ _ _ => Iff.rfl)
  refine Eq.trans ?_ (he.trans ?_)
  · apply measure_congr
    filter_upwards [regular S MeasurableSet.univ] with ω h
    apply propext
    exact ⟨fun ⟨x,hx,hl,hf⟩ => ⟨x,hf.inside.trans (Q.kept_sub S _),hl,hx,
        hf.requires hv h.1 h.2.1⟩,
      fun ⟨x,hs,hl,hx,ha⟩ => ⟨x,hx,hl,(first_iff hv h.1 h.2.1 hs hl).mpr ha⟩⟩
  · rw [← lintegral_indicator ht]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ B <;> simp [indicator,hx,H]

def delta (Q : Task) (S : Scene) (x : RowT (k+1)) :=
  Q.weight S (range x) - Q.weight S (beforeLast x)

theorem branch_price (hv : Q.Valid) (hb : Q.Borel) (hr : supportedBy R) (hs : sound S R)
    (hm : Measurable (fun z : RowT (k+1) × Sample => R (Q.next S z.1) (raw z.2))) :
    storm {ω | Q.branch S R k (raw ω)} =
      ∫⁻ x : RowT (k+1), if Q.legal S x then Q.delta S x *
        storm {ω | R (Q.next S x) (raw ω)} else 0 ∂iidArray base (k+1) := by
  refine (insertion (B := Q.gain S) hv hb hr hs hm
    (hb.const.gain S measurable_fst measurable_snd) (fun _ hl => skip_gain hv hl)).trans ?_
  apply lintegral_congr
  intro x
  have hm' : Measurable (fun ω => R (Q.next S x) (raw ω)) :=
    hm.comp (f := Prod.mk x) measurable_prodMk_left
  rw [product (x := x) hv hb hr hm']
  rfl

end Task

end RsaFormal.ForceFront.Positive
