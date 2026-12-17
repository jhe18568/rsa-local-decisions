import SoftShelteringPoissonRain.Fluctuation.Intensity.LowerBound

/-! # Finite subdivisions of a bounded Borel pose target by true conflict cliques -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

structure Division (S : Scene) (C : Set Pose) where
  ι : Type
  fin : Fintype ι
  cell : ι → Set Pose
  meas : ∀ i, MeasurableSet (cell i)
  sub : ∀ i, cell i ⊆ C
  covers : ∀ p ∈ C, ∃ i, p ∈ cell i
  sep : ∀ {i j p}, p ∈ cell i → p ∈ cell j → i = j
  clique : ∀ i, Clique S (cell i)

attribute [instance] Division.fin

variable {S : Scene} {C D : Set Pose}

namespace Division

def build (S : Scene) (hc : MeasurableSet C) (hb : Bornology.IsBounded C) : Division S C :=
  let U := {S with F := C, borel := hc, bounded := hb}
  let h := Frame.exists_fit U.compact U.solid
  let G := Frame.grid U h.choose_spec
  ⟨h.choose.Label U,inferInstance,G.cell,G.borel,G.sub,G.cover,G.separate,
    fun i p hp q hq => G.clique i p hp q hq⟩

def cut (P : Division S C) (hd : MeasurableSet D) (hs : D ⊆ C) : Division S D where
  ι := P.ι
  fin := P.fin
  cell i := D ∩ P.cell i
  meas i := hd.inter (P.meas i)
  sub _ := inter_subset_left
  covers p hp := by
    obtain ⟨i,hi⟩ := P.covers p (hs hp)
    exact ⟨i,hp,hi⟩
  sep := fun h h' => P.sep h.2 h'.2
  clique i := (P.clique i).sub inter_subset_right

variable (P : Division S C)

theorem total : (⋃ i, P.cell i) = C :=
  Subset.antisymm (iUnion_subset P.sub) (fun p hp => mem_iUnion.mpr (P.covers p hp))

theorem apart : Pairwise (Function.onFun Disjoint P.cell) :=
  fun _ _ hn => disjoint_left.mpr fun _ h h' => hn (P.sep h h')

theorem mass (hb : Bornology.IsBounded C) :
    ∑ i, poseMeasure.real (P.cell i) = poseMeasure.real C := by
  have h (i) := (hb.subset (P.sub i)).measure_lt_top (μ := poseMeasure)
  exact (measureReal_iUnion_fintype P.apart P.meas (fun i => (h i).ne)).symm.trans
    (congrArg (poseMeasure.real) P.total)

end Division

def occupants (S : Scene) (C : Set Pose) (T : ℝ≥0∞) (X : Sky) :=
  {p ∈ winnersAt S (X ∩ space plane) | p.1 ∈ C ∧ p ∈ active T}

def number (S : Scene) (C : Set Pose) (T : ℝ≥0∞) (ω : Sample) :=
  Measure.count.real (occupants S C T (raw ω))

variable {X : Sky}

theorem Clique.atMostOne (hc : Clique S C) (hx : RegularRain S univ X) (T) :
    (occupants S C T X).Subsingleton := by
  intro p hp q hq
  have he := hx.sub (Y := X ∩ space plane) inter_subset_left
  exact by_contra fun hn => winners_compatible he.1 he.2.1 hp.1 hq.1 hn (hc _ hp.2.1 _ hq.2.1)

theorem Clique.binary (hc : Clique S C) {ω} (hx : RegularRain S univ (raw ω)) (T) :
    number S C T ω = read S plane C T ω := by
  change Measure.count.real _ = flag _ _
  by_cases he : ω ∈ hitEvent S plane C T
  · have h : (occupants S C T (raw ω)).Nonempty := he
    obtain ⟨p,hp⟩ := h
    rw [(hc.atMostOne hx T).eq_singleton_of_mem hp,flag,indicator_of_mem he]
    simp [measureReal_def]
  · have h : occupants S C T (raw ω) = ∅ := eq_empty_iff_forall_notMem.mpr
      fun p h => he ⟨p,h.1,h.2⟩
    rw [h,flag,indicator_of_notMem he]
    simp

end RsaFormal.ForceFront.Fluctuation
