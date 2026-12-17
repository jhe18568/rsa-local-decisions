import SoftShelteringPoissonRain.DiskDecision.ClockPrice

/-! # The observable local event charged to one annulus and one time bin -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {n m : ℕ} {J : Finset (Fin n)} {y : Fin n}
  {z : Point} {R T : ℝ} {S : Set (Table (Fin n))} {q : RowT n}

/-- y is the last inner arrival. The comparison merely limits the
clocks of the uncharged outer labels by T. -/
structure Eligible (z : Point) (R : ℝ) (J : Finset (Fin n)) (y : Fin n) (m : ℕ)
    (T : ℝ) (S : Set (Table (Fin n))) (q : RowT n) : Prop where
  unique : Function.Injective q
  places : coords z q ∈ S
  space : ∀ i, (q i).1 ∈ halo z R
  core : ∀ i ∈ J, len (coords z q i) ≤ R
  time : ∀ i, (q i).2 ∈ Ioc 0 (epoch (m+1))
  outside : ∀ i ∉ J, (q i).2 ≤ T
  late : epoch m ≤ 1+(q y).2

def eventAtBin (z : Point) (R : ℝ) (J : Finset (Fin n)) (y : Fin n) (m : ℕ)
    (T : ℝ) (S : Set (Table (Fin n))) :=
  occurs {q | Eligible z R J y m T S q} (unionSlabs z R J)

theorem eligible_meas (hs : MeasurableSet S) (z R) (J : Finset (Fin n)) (y m T) :
    MeasurableSet {q | Eligible z R J y m T S q} := by
  have he (q) : Eligible z R J y m T S q ↔
      (∀ i j, q i = q j → i = j) ∧ coords z q ∈ S ∧ (∀ i, (q i).1 ∈ halo z R) ∧
      (∀ i ∈ J, len (coords z q i) ≤ R) ∧ (∀ i, (q i).2 ∈ Ioc 0 (epoch (m+1))) ∧
      (∀ i ∉ J, (q i).2 ≤ T) ∧ epoch m ≤ 1+(q y).2 :=
    ⟨fun h => ⟨fun _ _ hq => h.unique hq,h.places,h.space,h.core,h.time,h.outside,h.late⟩,
      fun ⟨ha,hb,hc,hd,he,hf,hg⟩ => ⟨fun {_ _} => ha _ _,hb,hc,hd,he,hf,hg⟩⟩
  simp only [he,ofPred_and]
  have ha (i : Fin n) : Measurable (fun q : RowT n => q i) := measurable_pi_apply _
  refine MeasurableSet.inter ?_ ((hs.preimage (coords_meas z)).inter
    (.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ ?_)))))
  · exact (Measurable.forall fun i => Measurable.forall fun j =>
      (measurableSet_eq_fun (ha i) (ha j)).mem.imp measurable_const).setOf
  · exact (Measurable.forall fun i => (ball_meas _ _).mem.comp (ha i).fst).setOf
  · exact (Measurable.forall fun i => measurable_const.imp (measurableSet_le
      ((euclid_cont (0:Point)).measurable.comp ((measurable_pi_apply i).comp (coords_meas z)))
      measurable_const).mem).setOf
  · exact (Measurable.forall fun i => measurableSet_Ioc.mem.comp (ha i).snd).setOf
  · exact (Measurable.forall fun i => measurable_const.imp (measurableSet_le (ha i).snd
      measurable_const).mem).setOf
  · exact measurableSet_le measurable_const (measurable_const.add (ha y).snd)

theorem event_bin_meas (hs : MeasurableSet S) (z R) (J : Finset (Fin n)) (y m T) :
    Measurable (fun ω => eventAtBin z R J y m T S (raw ω)) :=
  occurs_meas (eligible_meas hs z R J y m T) (slabs_meas _ _ _)

theorem event_bin_reads (z R) (J : Finset (Fin n)) (y m T) (S) :
    ReadsPart (space (halo z R)) (eventAtBin z R J y m T S) :=
  occurs_reads (fun _ h => range_subset_iff.mpr h.space) (fun _ _ => slabs_in _ _ _ _)

theorem Prefix.occurs (hp : Prefix z R J q X)
    (hr : RegularRain (arena z) plane (X ∩ space plane))
    (hx : range q ⊆ X) (he : Eligible z R J y m T S q) : eventAtBin z R J y m T S X :=
  ⟨q,hx,he,hp.no_rain hr⟩

theorem event_bin_mono {U : Set (Table (Fin n))} (hs : S ⊆ U) {X}
    (h : eventAtBin z R J y m T S X) : eventAtBin z R J y m T U X := by
  obtain ⟨q,hq,h,h'⟩ := h
  exact ⟨q,hq,{h with places := hs h.places},h'⟩

def binCost (J : Finset (Fin n)) (T : ℝ) (m : ℕ) :=
  ENNReal.ofReal delayFactor * ENNReal.ofReal (timeFactor n)^J.card *
    ENNReal.ofReal T^(Jᶜ).card * (4^m)⁻¹

theorem event_bound {l : ℕ} {w : Fin n → ℕ} (hs : MeasurableSet S)
    (hy : y ∈ J)
    (hw : ∀ q, Eligible z R J y m T S q → ∀ j ∈ J,
      baseArea * scale (w j) ≤ poseMeasure.real (stage z R (coords z q) j))
    (hl : ∀ q, Eligible z R J y m T S q →
      baseArea * scale (2*l) ≤ poseMeasure.real (stage z R (coords z q) y)) :
    storm {ω | eventAtBin z R J y m T S (raw ω)} ≤
      volume S * (binCost J T m * 2^l * 16^(∑ j ∈ J, w j)) := by
  let B := halo z R ×ˢ Ioc 0 (epoch (m+1))
  have hb : Bornology.IsBounded B := ((Disk.win_compact z _).isBounded.subset
    (ball_sub z (R+4))).prod (isCompact_Icc.isBounded.subset Ioc_subset_Icc_self)
  refine le_trans (split_charge z (eligible_meas hs _ R J y m T) (slabs_meas _ _ _)
    (fun q h => h.unique) hb (fun q h => range_subset_iff.mpr fun i => ⟨h.space i,h.time i⟩)
    (fun q _ => slabs_finite _ _ _ _) (fun q h i _ => (h.space i).1) hs (fun _ h => h.places)
    (stampPrice J w T) (stamp_meas _ _ _) (ENNReal.ofReal delayFactor * 2^l * (4^m)⁻¹) ?_) ?_
  swap
  · rw [stamp_integral,binCost]
    exact le_of_eq (by ac_rfl)
  intro q h
  have ht : ∀ i, 0 < (q i).2 := fun i => (h.time i).1
  rw [stamp_on J w (t := stamps q) ht h.outside]
  exact exp_discount measureReal_nonneg h.late
    ((mul_le_mul_of_nonneg_right (hl _ h) (ht y).le).trans (stage_bill ht hy z R))
    (cost_comparison (hw _ h) ht)

end RsaFormal.ForceFront.DiskDecision
