import SoftShelteringPoissonRain.DiskDecision.PairMoment

/-! # Actual center sets, their cardinalities and the sum of pair distances -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {z p : Point} {s h v u : ℝ} {X : Sky} {D : Set ℝ}

def thinPeaks (z : Point) (s h u : ℝ) (X : Sky) :=
  keys (thinLabels z s h u) peakKey X

/-- The geometric interpretation in terms of the actual winners through s,
including all of the empty-circle tests. The weight test permits right
triangles as well as acute ones and does not exclude other co-circular sites. -/
def peakWitness (z : Point) (s h : ℝ) (X : Sky) (p : Point) (a : Triple) :=
  ∃ r w, Support p r a w ∧ r ∈ Ioc 1 (1+h) ∧ r ≤ 5/4 ∧ euclid p z ≤ 10 ∧
    (∀ i, ∃ q ∈ winnersAt (arena z) X, q.2 ≤ s ∧ q.1.2 = a i) ∧
    ∀ q ∈ winnersAt (arena z) X, q.2 ≤ s → r ≤ euclid p q.1.2

theorem witness_iff {a : Triple} : peakWitness z s h X p a ↔
    ∃ q, (range q ⊆ X ∧ threeLabels z s h q X) ∧ peakKey q = p ∧ corners id q = a := by
  constructor
  · rintro ⟨r,w,hw,⟨hh,hb⟩,hl,hc,ho,he⟩
    choose q hq ht ha using ho
    have hak : corners id q = a := funext ha
    have hp : peakKey q = p := by rw [peakKey,hak,hw.centerOf_eq]
    have hr : r ∈ Icc (1/2:ℝ) (5/4) := ⟨by linarith,hl⟩
    refine ⟨q,⟨range_subset_iff.mpr fun i => (hq i).1,⟨fun i => ⟨hq i,ht i⟩,
      hak.symm ▸ hw.supported hr,?_,?_,?_,?_⟩⟩,hp,hak⟩
    · rwa [hak,hw.sizeOfCircle_eq]
    · rwa [hak,hw.sizeOfCircle_eq]
    · rwa [hak,hw.centerOf_eq]
    · rwa [vacantThrough,hak,hw.sizeOfCircle_eq,hw.centerOf_eq]
  · rintro ⟨q,⟨_,hp⟩,rfl,rfl⟩
    obtain ⟨hr,w,hw⟩ := hp.frame
    exact ⟨_,w,hw,⟨hp.high,hp.band⟩,hr.2,hp.near,fun i =>
      ⟨q i,(hp.old i).1,(hp.old i).2,rfl⟩,hp.empty⟩

theorem peaks_iff : p ∈ peaks z s h X ↔ ∃ a, peakWitness z s h X p a := by
  simp only [witness_iff]
  exact ⟨fun ⟨q,hq,he⟩ => ⟨_,q,hq,he,rfl⟩,
    fun ⟨_,q,hq,he,_⟩ => ⟨q,hq,he⟩⟩

theorem thinPeaks_iff : p ∈ thinPeaks z s h u X ↔
    ∃ a, peakWitness z s h X p a ∧ thinAt u a := by
  simp only [witness_iff]
  constructor
  · rintro ⟨q,⟨hq,hh,hu⟩,he⟩
    exact ⟨_,⟨q,⟨hq,hh⟩,he,rfl⟩,hu⟩
  · rintro ⟨_,⟨q,⟨hq,hh⟩,he,rfl⟩,hu⟩
    exact ⟨q,⟨hq,hh,hu⟩,he⟩

theorem average_ncard {n : ℕ} {R : Rule n} (hl : R.Local z) {α : Type} (f : RowT n → α) :
    average R f (fun _ => 1) =
      ∫⁻ ω, ((keys R f (raw ω)).ncard : ℝ≥0∞) ∂law plane :=
  lintegral_congr_ae ((regular (arena z) plane_meas).mono fun _ hr => tally_count hr hl f)

theorem single_counts :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ z s h, h ∈ Icc 0 ε →
      (∫⁻ ω, ((peaks z s h (raw ω)).ncard : ℝ≥0∞) ∂law plane) ≤ ENNReal.ofReal (C*h) ∧
      ∀ u, 0 ≤ u → (∫⁻ ω, ((thinPeaks z s h u (raw ω)).ncard : ℝ≥0∞) ∂law plane) ≤
        ENNReal.ofReal (C*h*u) := by
  obtain ⟨ε,C,he,hC,h₁⟩ := three_moment
  obtain ⟨δ,B,hd,hB,h₂⟩ := thin_moment
  refine ⟨min ε δ,C+B,lt_min he hd,add_pos hC hB,fun z s h hh => ?_⟩
  obtain ⟨ha,hb⟩ := le_min_iff.mp hh.2
  constructor
  · rw [← show _ = (∫⁻ ω, ((peaks z s h (raw ω)).ncard : ℝ≥0∞) ∂law plane) from
      average_ncard (three_local z s h) peakKey]
    refine ((key_price (three_local _ _ _) _).trans (h₁ _ _ _ ⟨hh.1,ha⟩)).trans ?_
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le) hh.1)
  · intro u hu
    rw [← show _ = (∫⁻ ω, ((thinPeaks z s h u (raw ω)).ncard : ℝ≥0∞) ∂law plane) from
      average_ncard (thin_local z s h u) peakKey]
    refine ((key_price (thin_local _ _ _ _) _).trans (h₂ _ _ _ _ ⟨hh.1,hb⟩ hu)).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) hh.1) hu)

def pairSum (z : Point) (s v h : ℝ) (D : Set ℝ) (g : Point × Point → ℝ≥0∞) :=
  average (twoLabels z s v h D) pairKey g

def distanceCost (p : Point × Point) := ENNReal.ofReal (gapSize p)

theorem distance_meas : Measurable distanceCost := gapSize_meas.ennreal_ofReal

theorem pairSum_meas (z s v h) (hd : MeasurableSet D)
    {g : Point × Point → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun ω => ∑' a : ↥(pairsAt z s v h D (raw ω)), g a.val) :=
  tally_meas (two_meas _ _ _ _ hd) pairKey_meas hg

theorem pairSum_count (z s v h D) :
    pairSum z s v h D (fun _ => 1) =
      ∫⁻ ω, ((pairsAt z s v h D (raw ω)).ncard : ℝ≥0∞) ∂law plane :=
  average_ncard (two_local _ _ _ _ _) _

theorem pairSum_distance (z s v h D) :
    pairSum z s v h D distanceCost =
      ∫⁻ ω, ∑' a : ↥(pairsAt z s v h D (raw ω)), ENNReal.ofReal (euclid a.val.1 a.val.2)
        ∂law plane := rfl

end RsaFormal.ForceFront.DiskDecision
