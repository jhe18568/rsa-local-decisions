import SoftShelteringPoissonRain.DiskDecision.MergedTests

/-! # A union bound over all original Poisson label tuples, chosen after observing the rain -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {n : ℕ} {P : RowT n → Sky → Prop} {D : Sky}

def clockList (x : RowT n) := toLex (fun i => (x i).2)

def selected (P : RowT n → Sky → Prop) (x : RowT n) (X : Sky) :=
  P x X ∧ ¬ ∃ y : RowT n, range y ⊆ X ∧ P y X ∧ clockList y < clockList x

theorem lex_meas : Measurable (fun z : (RowT n × Sample) × RowT n =>
    clockList z.2 < clockList z.1.1) := by
  have hx (i : Fin n) : Measurable (fun z : (RowT n × Sample) × RowT n => (z.1.1 i).2) :=
    ((measurable_pi_apply i).comp measurable_fst.fst).snd
  have hy (i : Fin n) : Measurable (fun z : (RowT n × Sample) × RowT n => (z.2 i).2) :=
    ((measurable_pi_apply i).comp measurable_snd).snd
  change Measurable (fun z : (RowT n × Sample) × RowT n =>
    ∃ i, (∀ j, j < i → (z.2 j).2 = (z.1.1 j).2) ∧ (z.2 i).2 < (z.1.1 i).2)
  exact Measurable.exists fun i => (Measurable.forall fun j =>
    measurable_const.imp (measurableSet_eq_fun (hy j) (hx j)).mem).and
      (measurableSet_lt (hy i) (hx i)).mem

theorem selected_meas (hp : Measurable (fun z : RowT n × Sample => P z.1 (raw z.2))) :
    Measurable (fun z : RowT n × Sample => selected P z.1 (raw z.2)) :=
  hp.and (select_n n measurable_snd
    (A := fun z y => P y (raw z.2) ∧ clockList y < clockList z.1)
    ((hp.comp (measurable_snd.prodMk measurable_fst.snd)).and lex_meas)).not

theorem selection_unique {X : Sky} (hd : Distinct X) {x y : RowT n}
    (hx : range x ⊆ X) (hy : range y ⊆ X)
    (hs : selected P x X) (ht : selected P y X) : x = y := by
  have he := le_antisymm (le_of_not_gt fun h => hs.2 ⟨y,hy,ht.1,h⟩)
    (le_of_not_gt fun h => ht.2 ⟨x,hx,hs.1,h⟩)
  exact funext fun i => hd (hx ⟨i,rfl⟩) (hy ⟨i,rfl⟩) (congrFun (toLex.injective he) i)

/-- The selection is used only to invoke the exact single-valued
insertion theorem. Nothing in the right side conditions on its success. -/
theorem tuples_le (hp : Measurable (fun z : RowT n × Sample => P z.1 (raw z.2)))
    (hi : ∀ x X, P x X → Function.Injective x)
    (hd : Bornology.IsBounded D) (hb : ∀ x X, P x X → range x ⊆ D) :
    storm {ω | ∃ x, range x ⊆ raw ω ∧ P x (raw ω)} ≤
      ∫⁻ x, storm {ω | P x (range x ∪ raw ω)} ∂iidArray base n := by
  have he := tuples (G := Distinct) distinct_meas.mem (distinct univ) (selected_meas hp)
    (fun x X h => hi x X h.1) (fun _ h _ _ => selection_unique h)
  refine le_trans (b := storm {ω | ∃ x, range x ⊆ raw ω ∧ selected P x (raw ω)})
    (measure_mono_ae ?_) (he.trans_le (lintegral_mono fun x => measure_mono fun _ h => h.1))
  filter_upwards [aligned base] with ω ha hu
  let A := {x | range x ⊆ raw ω ∧ P x (raw ω)}
  have hf : A.Finite := (Set.Finite.pi' (ι := Fin n) (t := fun _ => raw ω ∩ D)
    (fun _ => ha.locally_finite hd)).subset fun x hx i =>
      ⟨hx.1 ⟨i,rfl⟩,hb x _ hx.2 ⟨i,rfl⟩⟩
  obtain ⟨x,hx,hm⟩ := hf.toFinset.exists_min_image clockList
    (hf.toFinset_nonempty.mpr (show A.Nonempty from hu))
  have hh := hf.mem_toFinset.mp hx
  exact ⟨x,hh.1,hh.2,fun ⟨y,hy,hp,hlt⟩ =>
    hlt.not_ge (hm y (hf.mem_toFinset.mpr ⟨hy,hp⟩))⟩

theorem avoids_table (x : RowT n) : ∀ᵐ ω ∂storm, Disjoint (raw ω) (range x) := by
  have hv (i : Fin n) : ∀ᵐ ω ∂storm, ∀ p ∈ raw ω, p.2 ≠ (x i).2 := by
    have he : base (Prod.snd ⁻¹' {(x i).2}) = 0 :=
      le_bot_iff.mp ((Measure.restrict_le_self _).trans_eq (atomless_time _))
    exact supported ((measurableSet_singleton _).preimage measurable_snd).compl
      (measure_eq_zero_iff_ae_notMem.mp he)
  filter_upwards [ae_all_iff.mpr hv] with ω h
  exact disjoint_left.mpr fun p hp ⟨i,hi⟩ => h i p hp (congrArg Prod.snd hi.symm)

end RsaFormal.ForceFront.DiskDecision
