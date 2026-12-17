import SoftShelteringPoissonRain.DiskDecision.Unmarked

/-! # Unweighted label counts and the tail bound obtained from a time moment -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {n : ℕ} {z : Point} {R : Rule n} {t : RowT n → ℝ} {S : ℝ}

def Rule.after (R : Rule n) (t : RowT n → ℝ) (S : ℝ) : Rule n :=
  fun q X => R q X ∧ S < t q

def number (R : Rule n) := average R id (fun _ => 1)

theorem Rule.after_borel (hr : R.Borel) (ht : Measurable t) (S : ℝ) :
    (R.after t S).Borel :=
  Measurable.and hr (measurableSet_lt measurable_const (ht.comp measurable_fst)).mem

theorem Rule.after_local (h : R.Local z) (t : RowT n → ℝ) (S : ℝ) :
    (R.after t S).Local z := fun q X hh => h q X hh.1

theorem keys_id (R : Rule n) (X) :
    keys R id X = {q | range q ⊆ X ∧ R q X} := image_id _

theorem number_eq (hl : R.Local z) :
    number R = ∫⁻ ω, ({q | range q ⊆ raw ω ∧ R q (raw ω)}.ncard : ℝ≥0∞) ∂law plane := by
  apply lintegral_congr_ae
  filter_upwards [regular (arena z) plane_meas] with ω h
  exact (tally_count h hl id).trans (by rw [keys_id])

theorem moment_meas (hr : R.Borel) (ht : Measurable t) :
    Measurable (fun ω => tally R id (timeWeight ∘ t) (raw ω)) :=
  tally_meas hr measurable_id (timeWeight_meas.comp ht)

theorem number_meas (hr : R.Borel) :
    Measurable (fun ω => tally R id (fun _ => 1) (raw ω)) :=
  tally_meas hr measurable_id measurable_const

theorem after_le (R : Rule n) (t : RowT n → ℝ) (hs : 0 < S) :
    number (R.after t S) ≤ moment R t * ENNReal.ofReal (S^(-timePower)) := by
  rw [moment,average,← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro ω
  change tally (R.after t S) id (fun _ => 1) (raw ω) ≤
    tally R id (timeWeight ∘ t) (raw ω) * _
  unfold tally
  rw [← ENNReal.tsum_mul_right]
  refine tally_mono (R := R.after t S) (U := R) (f := id) (X := raw ω) (g := fun _ => 1)
    (h := fun q => timeWeight (t q) * ENNReal.ofReal (S^(-timePower)))
    (fun _ _ h => h.1) ?_
  intro q _ hq
  change 1 ≤ timeWeight (t q) * ENNReal.ofReal (S^(-timePower))
  have ht : 0 < t q := hs.trans hq.2
  have hp := Real.rpow_pos_of_pos hs timePower
  have hu := Real.rpow_le_rpow hs.le (hq.2.le.trans (le_add_of_nonneg_left zero_le_one))
    timePower_pos.le
  rw [timeWeight,← ENNReal.ofReal_mul (by positivity),Real.rpow_neg hs.le,← div_eq_mul_inv]
  exact ENNReal.one_le_ofReal.mpr ((one_le_div hp).mpr hu)

theorem number_le (hl : R.Local z) (ht : ∀ q X, R q X → ∃ i, t q = (q i).2) :
    number R ≤ moment R t := by
  apply lintegral_mono_ae
  filter_upwards [regular (arena z) plane_meas] with ω hr
  refine tally_mono (R := R) (U := R) (f := id) (fun _ _ h => h) ?_
  intro q _ hq
  obtain ⟨i,hi⟩ := ht _ _ hq
  have hu : 0 ≤ t q := hi.symm ▸ (show 0 < (q i).2 from (hr.2.2 (hl _ _ hq i).1.1).2).le
  exact ENNReal.one_le_ofReal.mpr
    (Real.one_le_rpow (le_add_of_nonneg_right hu) timePower_pos.le)

theorem number_subset {U : Rule n} (h : ∀ q X, R q X → U q X) : number R ≤ number U :=
  lintegral_mono fun _ => tally_mono (f := id)
    (fun _ _ hh => h _ _ hh) fun _ _ _ => le_rfl

theorem moment_subset {U : Rule n} (h : ∀ q X, R q X → U q X) (t : RowT n → ℝ) :
    moment R t ≤ moment U t :=
  lintegral_mono fun _ => tally_mono (f := id)
    (fun _ _ hh => h _ _ hh) fun _ _ _ => le_rfl

end RsaFormal.ForceFront.DiskDecision
