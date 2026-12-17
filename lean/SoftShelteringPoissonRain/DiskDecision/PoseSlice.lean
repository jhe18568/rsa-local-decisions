import SoftShelteringPoissonRain.DiskDecision.TimeDensity

/-! # Separating the pose table, the inner labels and their time-dependent test -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {n : ℕ} {J : Finset (Fin n)} {i : ℕ} {z : Point} {y : Fin n} {δ : ℝ}
  {B : Set (Fin n → Pose)} {g : RowT n → ℝ≥0∞}

def Layout (z : Point) (i : ℕ) (J : Finset (Fin n)) (x : Fin n → Pose) :=
  (∀ j, x j ∈ halo z (radius i)) ∧ ∀ j, x j ∈ ball z (radius i) ↔ j ∈ J

def poseTable (q : RowT n) := fun j => (q j).1

def sliceRows (J : Finset (Fin n)) (B : Set (Fin n → Pose)) :=
  {q : RowT n | poseTable q ∈ B ∧ stamps q ∈ orderedTimes J}

theorem poseTable_meas (n) : Measurable (poseTable (n := n)) :=
  Measurable.of_eval fun _ => (measurable_pi_apply _).fst

theorem sliceRows_meas (J : Finset (Fin n)) (hb : MeasurableSet B) :
    MeasurableSet (sliceRows J B) :=
  (hb.preimage (poseTable_meas _)).inter ((orderedTimes_meas J).preimage stamps_meas)

theorem Layout.slots {x} (hl : Layout z i J x) (t) :
    innerList z i (stampOn x t) = J := by
  ext j
  rw [innerList,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
  exact hl.2 j

theorem table_product (J : Finset (Fin n)) (hb : MeasurableSet B)
    (hg : Measurable g) :
    (∫⁻ q in sliceRows J B, g q ∂iidArray base n) =
      ∫⁻ x in B, ∫⁻ t in orderedTimes J, g (stampOn x t) ∂iidArray times n
        ∂iidArray poseMeasure n := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow Pose ℝ (Fin n)
  have he : MeasurePreserving e (iidArray base n)
      ((iidArray poseMeasure n).prod (iidArray times n)) := by
    rw [split_base]
    exact measurePreserving_arrowProdEquivProdArrow _ _ _ _ _
  have hp := (he.symm e).restrict_preimage (sliceRows_meas J hb)
  have hq := hp.lintegral_comp hg
  have hs : e.symm ⁻¹' sliceRows J B = B ×ˢ orderedTimes J := rfl
  rw [hs,← Measure.prod_restrict] at hq
  exact hq.symm.trans (lintegral_prod (g ∘ e.symm) (hg.comp e.symm.measurable).aemeasurable)

def positionRates (z : Point) (i : ℕ) (x : Fin n → Pose) (j : Fin n) :=
  poseMeasure.real (stage z (radius i) (fun k => (x k).2-z) j)

def fixedVoid (z : Point) (i : ℕ) (J : Finset (Fin n)) (q : RowT n) :=
  ENNReal.ofReal (exp (-base.real (unionSlabs z (radius i) J q)))

theorem fixedVoid_meas (z i) (J : Finset (Fin n)) : Measurable (fixedVoid z i J) :=
  (measurable_measure_prodMk_left (ν := base)
    (slabs_meas z (radius i) J)).ennreal_toReal.neg.exp.ennreal_ofReal

theorem comparison_slice (J : Finset (Fin n)) (hb : MeasurableSet B)
    (hl : ∀ x ∈ B, Layout z i J x) (hg : Measurable g) :
    comparison z i (sliceRows J B) g =
      ∫⁻ x in B, ∫⁻ t in orderedTimes J, g (stampOn x t) *
        waitingPrice (positionRates z i x) J (stampOn x t) ∂iidArray times n
        ∂iidArray poseMeasure n := by
  have hm : Measurable (fun q => g q * fixedVoid z i J q) := hg.mul (fixedVoid_meas _ _ _)
  refine Eq.trans ?_ ((table_product J hb hm).trans ?_)
  · apply setLIntegral_congr_fun (sliceRows_meas J hb)
    intro q hq
    have he : innerList z i q = J := (hl _ hq.1).slots (stamps q)
    simp only [voidPrice,fixedVoid,increment_product,he]
  · simp only [fixedVoid,increment_product]
    rfl

/-- A test of positions and inner times. This allows arbitrary dependence
on the order and measured positions of the selected labels. -/
def InnerTimes (J : Finset (Fin n)) (g : RowT n → ℝ≥0∞) :=
  ∀ x t t', (∀ j ∈ J, t j = t' j) → g (stampOn x t) = g (stampOn x t')

def retained (z : Point) (y : Fin n) (δ : ℝ) (g : RowT n → ℝ≥0∞) (q : RowT n) :=
  g q * timeWeight (q y).2 * ENNReal.ofReal (exp (δ * tableLog z 0 q))

theorem retained_meas (z) (y : Fin n) (δ) (hg : Measurable g) :
    Measurable (retained z y δ g) := by
  have ht : Measurable (fun q : RowT n => (q y).2) := (measurable_pi_apply y).snd
  exact (hg.mul (timeWeight_meas.comp ht)).mul
    (measurable_const.mul (tableLog_meas _ _ _)).exp.ennreal_ofReal

def innerOnly (J : Finset (Fin n)) (v : ↥J → ℝ) (j : Fin n) :=
  if h : j ∈ J then v ⟨j,h⟩ else 0

theorem innerOnly_meas (J : Finset (Fin n)) (x) :
    Measurable (fun v => stampOn x (innerOnly J v)) := by
  refine Measurable.of_eval fun j => measurable_const.prodMk ?_
  by_cases h : j ∈ J
  · simp only [innerOnly,dite_eq_left h]
    exact measurable_pi_apply _
  · simp only [innerOnly,dite_eq_right h]
    exact measurable_const

theorem keep_inside {x} (hl : Layout z i J x) (hy : y ∈ J) (hi : i = 0 → δ = 0)
    (hg : InnerTimes J g) (t : Fin n → ℝ) :
    retained z y δ g (stampOn x t) =
      retained z y δ g (stampOn x (innerOnly J (chooseTimes J t))) := by
  let t' := innerOnly J (chooseTimes J t)
  have he (j) (hj : j ∈ J) : t j = t' j := by simp [t',innerOnly,hj,chooseTimes]
  have hs : δ * tableLog z 0 (stampOn x t) = δ * tableLog z 0 (stampOn x t') := by
    rcases Nat.eq_zero_or_pos i with hi'|hi'
    · simp [hi hi']
    · apply congrArg (δ * ·)
      apply Finset.sum_congr (show ringSlots z 0 (stampOn x t) = ringSlots z 0 (stampOn x t')
        from rfl)
      intro j hj
      have hk := (hl.slots t').subset (ring_before hi' _ hj)
      exact congrArg (fun a => log (1+a)) (he _ hk)
  unfold retained
  rw [hg _ _ t' he,hs]
  change _ * timeWeight (t y) * _ = _
  rw [he y hy]
  rfl

end RsaFormal.ForceFront.DiskDecision
