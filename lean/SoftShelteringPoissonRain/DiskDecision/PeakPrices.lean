import SoftShelteringPoissonRain.DiskDecision.LongHoles

/-! # All peak prices dominate any choice of representatives of the open holes -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


def peakCount (z : Point) (s h : ℝ) := tally (threeLabels z s h) peakKey (fun _ => 1)

def flatCount (z : Point) (s h u : ℝ) := tally (thinLabels z s h u) peakKey (fun _ => 1)

def diameterTotal (z : Point) (s h : ℝ) (X : Sky) :=
  ENNReal.ofReal h * peakCount z s h X +
    ∑' j, ENNReal.ofReal (2^(j+1)*h) * flatCount z s h (thinWidth j) X

def distanceTotal (z : Point) (s h : ℝ) :=
  tally (twoLabels z s h h univ) pairKey distanceCost

theorem peakCount_meas (z s h) : Measurable (fun ω => peakCount z s h (raw ω)) :=
  tally_meas (three_meas _ _ _) peakKey_meas measurable_const

theorem flatCount_meas (z s h u) : Measurable (fun ω => flatCount z s h u (raw ω)) :=
  tally_meas (thin_meas _ _ _ _) peakKey_meas measurable_const

theorem diameterTotal_meas (z s h) : Measurable (fun ω => diameterTotal z s h (raw ω)) :=
  (measurable_const.mul (peakCount_meas _ _ _)).add
    (Measurable.tsum fun _ => measurable_const.mul (flatCount_meas _ _ _ _))

theorem distanceTotal_meas (z s h) : Measurable (fun ω => distanceTotal z s h (raw ω)) :=
  pairSum_meas z s h h MeasurableSet.univ distance_meas

theorem diameter_total (z s h X) :
    ∑' p, diameterPrice z s h X p = diameterTotal z s h X := by
  simp only [diameterPrice,ENNReal.tsum_add,ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm (α := Point) (β := ℕ)]
  simp only [ENNReal.tsum_mul_left,diameterTotal,peakCount,flatCount,tally_indicator,peaks,thinPeaks]

variable {z : Point} {s h : ℝ} {X : Sky}
  {P : ↥(holes z (X ∩ byTime s)) → Point}

theorem Represents.priced (hr : RegularRain (arena z) plane X)
    (hp : Represents z (X ∩ byTime s) h P) (D) : P D ∈ peaks z s h X := by
  obtain ⟨_,a,_,ha,hb⟩ := hp D
  exact peaks_iff.mpr ⟨a,ha.witness hr hb⟩

theorem diameter_sum [Fintype ↥(holes z (X ∩ byTime s))]
    (hr : RegularRain (arena z) plane X)
    (hp : Represents z (X ∩ byTime s) h P)
    (hh : Small h) (hm : mass z (X ∩ byTime s) < π/16*h^2) :
    ENNReal.ofReal (∑ D : ↥(holes z (X ∩ byTime s)), holeDiam D.val) ≤
      diameterTotal z s h X := by
  rw [← diameter_total,ENNReal.ofReal_sum_of_nonneg (fun D _ => (hp.span hh D).1)]
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective hp.injective
    (diameterPrice z s h X))
  rw [tsum_fintype]
  apply Finset.sum_le_sum
  intro D _
  obtain ⟨_,_,_,ha,hb⟩ := hp D
  exact ha.diameter_price hr D.property hh hb hm

theorem distance_total [Fintype ↥(holes z (X ∩ byTime s))]
    (hr : RegularRain (arena z) plane X) (hp : Represents z (X ∩ byTime s) h P) :
    ENNReal.ofReal (∑ D, ∑ E, euclid (P D) (P E)) ≤ distanceTotal z s h X := by
  let G := (pairsAt z s h h univ X).indicator distanceCost
  let W := ↥(holes z (X ∩ byTime s))
  have hi : Function.Injective (Prod.map P P) := by
    intro a b he
    exact Prod.ext (hp.injective (congrArg Prod.fst he)) (hp.injective (congrArg Prod.snd he))
  have ht : ∑' e : W × W, G (P e.1,P e.2) ≤ distanceTotal z s h X := by
    rw [distanceTotal,tally_indicator]
    exact ENNReal.tsum_comp_le_tsum_of_injective hi G
  rw [tsum_fintype,Fintype.sum_prod_type] at ht
  refine le_trans ?_ ht
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => euclid_nn _ _)]
  apply Finset.sum_le_sum
  intro D _
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => euclid_nn _ _)]
  apply Finset.sum_le_sum
  intro E _
  by_cases hn : P D = P E
  · rw [hn,zero_dist,ENNReal.ofReal_zero]; exact bot_le
  · have hmem : (P D,P E) ∈ pairsAt z s h h univ X :=
      pairsAt_iff.mpr ⟨hp.priced hr _,hp.priced hr _,hn,trivial⟩
    exact (indicator_of_mem hmem distanceCost).symm.le

end RsaFormal.ForceFront.DiskDecision
