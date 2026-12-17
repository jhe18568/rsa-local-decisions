import SoftShelteringPoissonRain.DiskDecision.LogScore

/-! # The same annular logarithmic sums on the physical and comparison tables -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {n : ℕ} {i k : ℕ} {X : Sky} {z : Point} {y : Fin n} {q : RowT n}
  {A : Set (RowT n)} {g : RowT n → ℝ≥0∞}

def ringSlots (z : Point) (k : ℕ) (q : RowT n) :=
  Finset.univ.filter (fun j => (q j).1 ∈ fringe z k)

def tableLog (z : Point) (k : ℕ) (q : RowT n) :=
  ∑ j ∈ ringSlots z k q, lateLog (q j)

theorem tableLog_meas (z k n) : Measurable (tableLog (n := n) z k) := by
  unfold tableLog ringSlots
  simp_rw [Finset.sum_filter]
  have hf : MeasurableSet (fringe z k) := (ball_meas _ _).diff (ball_meas _ _)
  have hm (j : Fin n) : Measurable (fun q : RowT n => q j) := measurable_pi_apply j
  exact Finset.measurable_fun_sum _ fun j _ => Measurable.ite
    (hf.preimage (hm j).fst) (lateLog_meas.comp (hm j)) measurable_const

theorem prefix_annulus (h : prefixRows z i y q X) (hk : k ≤ i) :
    ringMembers z {k} X (q y).2 = ↑((ringSlots z k q).image q) := by
  ext p
  have hl : radius k ≤ radius i := by
    unfold radius
    linarith [Nat.cast_le (α := ℝ) |>.mpr hk]
  constructor
  · rintro ⟨hp,⟨j,hj,hf⟩,ht⟩
    rw [Finset.mem_singleton.mp hj] at hf
    have hu : p ∈ cohort z X (q y) i :=
      ⟨hp,⟨hf.1.1,by linarith [hf.1.2]⟩,ht⟩
    obtain ⟨l,rfl⟩ := h.2.2.symm.subset hu
    exact Finset.mem_image.mpr ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩,rfl⟩
  · intro hp
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
    have hh := h.2.2.subset (mem_range_self j)
    exact ⟨hh.1,⟨k,Finset.mem_singleton_self k,(Finset.mem_filter.mp hj).2⟩,hh.2.2⟩

theorem prefix_score (hr : RegularRain (arena z) plane (X ∩ space plane))
    (h : prefixRows z i y q X) (hk : k ≤ i) :
    (logScore z {k} X (q y).2).toReal = tableLog z k q := by
  have hf := member_finite hr {k} (q y).2
  have he : hf.toFinset = (ringSlots z k q).image q :=
    Finset.coe_injective (hf.coe_toFinset.trans (prefix_annulus h hk))
  rw [logScore_eq hr,ENNReal.toReal_ofReal (Finset.sum_nonneg (fun _ hp =>
    lateLog_nonneg hr (hf.mem_toFinset.mp hp).1)),he,Finset.sum_image
      h.2.1.injective.of_comp.injOn]
  rfl

def cutTime (z : Point) (i : ℕ) (y : Fin n) (A : Set (RowT n)) (ω : Sample) :=
  (tally (designated z i y A) id (fun q => ENNReal.ofReal (q y).2) (raw ω)).toReal

theorem cutTime_meas (z i) (y : Fin n) (ha : MeasurableSet A) :
    Measurable (cutTime z i y A) := by
  have hm : Measurable (fun q : RowT n => ENNReal.ofReal (q y).2) :=
    (measurable_pi_apply y).snd.ennreal_ofReal
  exact (tally_meas (designated_borel _ _ _ ha) measurable_id hm).ennreal_toReal

theorem designated_unique (z i) (y : Fin n) (ha : MeasurableSet A) :
    Canonical (designated z i y A) :=
  ⟨designated_borel z i y ha,fun _ _ h => h.2.2.1.injective.of_comp,
    fun _ hd _ _ _ _ h h' => prefixRows_unique hd h.2 h'.2⟩

theorem cutTime_eq {ω : Sample} (hd : Distinct (raw ω)) (ha : MeasurableSet A)
    (hr : designated z i y A q (raw ω)) :
    cutTime z i y A ω = (q y).2 := by
  have hs : range q ⊆ raw ω := fun _ h => (hr.2.2.2.subset h).1.1.1
  rw [cutTime,(designated_unique z i y ha).sole hd hs hr,ENNReal.toReal_ofReal (hr.2.1 y).le]

def exponentialWeight (u v δ : ℝ) := ENNReal.ofReal (exp (-2*u+δ*v))

def markWeight (z : Point) (i : ℕ) (y : Fin n) (δ : ℝ)
    (g : RowT n → ℝ≥0∞) (q : RowT n) :=
  g q * timeWeight (q y).2 * exponentialWeight (tableLog z i q) (tableLog z 0 q) δ

theorem markWeight_meas (z i) (y : Fin n) (δ : ℝ) (hg : Measurable g) :
    Measurable (markWeight z i y δ g) := by
  have ht : Measurable (fun q : RowT n => (q y).2) := (measurable_pi_apply y).snd
  exact (hg.mul (timeWeight_meas.comp ht)).mul
    (((measurable_const.mul (tableLog_meas z i n)).add
      (measurable_const.mul (tableLog_meas z 0 n))).exp.ennreal_ofReal)

def physicalWeight (z : Point) (i : ℕ) (y : Fin n) (δ : ℝ)
    (A : Set (RowT n)) (g : RowT n → ℝ≥0∞) (ω : Sample) :=
  let t := cutTime z i y A ω
  tally (designated z i y A) id (fun q => g q * timeWeight (q y).2) (raw ω) *
    exponentialWeight (logScore z {i} (raw ω) t).toReal (logScore z {0} (raw ω) t).toReal δ

theorem physicalWeight_eq (z i) (y : Fin n) (δ : ℝ) (ha : MeasurableSet A)
    {ω : Sample} (hd : Distinct (raw ω)) (hr : RegularRain (arena z) plane (raw ω ∩ space plane))
    (g : RowT n → ℝ≥0∞) :
    physicalWeight z i y δ A g ω =
      tally (designated z i y A) id (markWeight z i y δ g) (raw ω) := by
  by_cases h : ∃ q, range q ⊆ raw ω ∧ designated z i y A q (raw ω)
  · obtain ⟨q,hq,h⟩ := h
    have hh := (designated_unique z i y ha).sole hd hq h
    dsimp only [physicalWeight]
    rw [cutTime_eq hd ha h,hh,hh,prefix_score hr h.2 le_rfl,prefix_score hr h.2 (Nat.zero_le i)]
    rfl
  · simp only [physicalWeight,empty_tally h,zero_mul]

end RsaFormal.ForceFront.DiskDecision
