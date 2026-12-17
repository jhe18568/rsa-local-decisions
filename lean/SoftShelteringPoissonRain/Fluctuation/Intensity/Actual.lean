import SoftShelteringPoissonRain.Fluctuation.Intensity.Partition

/-! # Equality of the counting observable and the sum of hit indicators -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

variable {S : Scene} {C : Set Pose} {T : ℝ≥0∞} {X : Sky} {ω : Sample}

theorem occupant_union {ι : Type} (D : ι → Set Pose) (h : (⋃ i, D i) = C)
    (S : Scene) (T X) : occupants S C T X = ⋃ i, occupants S (D i) T X := by
  ext p
  rw [occupants,mem_ofPred_eq,← h,mem_iUnion,mem_iUnion]
  exact ⟨fun ⟨hp,⟨i,hi⟩,ht⟩ => ⟨i,hp,hi,ht⟩,fun ⟨i,hp,hi,ht⟩ => ⟨hp,⟨i,hi⟩,ht⟩⟩

theorem number_union {ι : Type} [Fintype ι] (D : ι → Set Pose) (h : (⋃ i, D i) = C)
    (hs : Pairwise (Function.onFun Disjoint D))
    (hf : ∀ i, (occupants S (D i) T (raw ω)).Finite) :
    number S C T ω = ∑ i, number S (D i) T ω := by
  rw [number,occupant_union D h]
  exact measureReal_iUnion_fintype (f := fun i => occupants S (D i) T (raw ω))
    (fun i j hn => disjoint_left.mpr fun p hp hq => disjoint_left.mp (hs hn) hp.2.1 hq.2.1)
    (fun i => (hf i).measurableSet) (fun i => (Measure.count_apply_lt_top.mpr (hf i)).ne)

namespace Division

variable (P : Division S C)

include P in
theorem finite (hx : RegularRain S univ X) (T) :
    (occupants S C T X).Finite := by
  rw [occupant_union P.cell P.total]
  exact finite_iUnion fun i => ((P.clique i).atMostOne hx T).finite

include P in
theorem true_count (hx : RegularRain S univ (raw ω)) (T) : number S C T ω =
    ((Prod.fst '' occupants S C T (raw ω)).ncard : ℝ) := by
  have h : Set.InjOn Prod.fst (occupants S C T (raw ω)) := by
    intro p hp q hq he
    obtain ⟨i,hi⟩ := P.covers _ hp.2.1
    exact (P.clique i).atMostOne hx T (x := p) (y := q)
      ⟨hp.1,hi,hp.2.2⟩ ⟨hq.1,he ▸ hi,hq.2.2⟩
  rw [number,measureReal_def,Measure.count_apply_finite _ (P.finite hx T),
    ENNReal.toReal_natCast,h.ncard_image,ncard_eq_toFinset_card _ (P.finite hx T)]

def unit (T) (i : P.ι) := read S plane (P.cell i) T

theorem unit_L2 (T) (i) : MemLp (P.unit T i) 2 storm :=
  flag_L2 (event_meas _ plane_meas (P.meas i) _)

theorem counted (hx : RegularRain S univ (raw ω)) (T) :
    number S C T ω = ∑ i, P.unit T i ω := by
  rw [number_union P.cell P.total P.apart (fun i => ((P.clique i).atMostOne hx T).finite)]
  exact Finset.sum_congr rfl fun i _ => (P.clique i).binary hx T

theorem ae_sum (T) : number S C T =ᵐ[storm] ∑ i, P.unit T i := by
  filter_upwards [regular S MeasurableSet.univ] with ω hx
  rw [Finset.sum_apply]
  exact P.counted hx T

include P in
theorem L2 (T) : MemLp (number S C T) 2 storm :=
  (memLp_finsetSum' _ (fun i _ => P.unit_L2 T i)).ae_eq (P.ae_sum T).symm

end Division

end RsaFormal.ForceFront.Fluctuation
