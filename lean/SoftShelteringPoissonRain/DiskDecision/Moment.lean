import SoftShelteringPoissonRain.DiskDecision.Packing

/-! # A positive time moment retained after summing the bins of the last arrival -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


def timePower : ℝ := 1/32

theorem timePower_pos : 0 < timePower := by unfold timePower; norm_num

def timeWeight (t : ℝ) := ENNReal.ofReal ((1+t)^timePower)

def ratio := ENNReal.ofReal (3/4)

def binFactor := (2:ℝ≥0∞) * (1-ratio)⁻¹

theorem binFactor_finite : binFactor ≠ ⊤ := by
  have hh : ratio < 1 := ENNReal.ofReal_lt_one.mpr (by norm_num)
  exact ENNReal.mul_ne_top (by finiteness) (ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hh).ne')

theorem timeWeight_meas : Measurable timeWeight :=
  ((measurable_const.add measurable_id).pow_const timePower).ennreal_ofReal

theorem bin_power {u : ℝ} {m : ℕ} (hu : 0 ≤ u) (ht : u ≤ epoch (m+1)) :
    timeWeight u ≤ 2 * ratio^m * 2^m := by
  have he : 1 + u ≤ (2 * ((3/4:ℝ)^m) * 2^m)^32 := by
    rw [epoch_power,mul_add,pow_add,mul_one] at ht
    have ha : (1:ℝ) ≤ ((2:ℝ)^16)^m := one_le_pow₀ (one_le_pow₀ (by norm_num))
    have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2^16)
      (by norm_num : (2:ℝ)^16 ≤ (3/2)^32) m
    rw [← pow_mul] at ha
    rw [← pow_mul,← pow_mul] at hb
    rw [mul_assoc,← mul_pow,show (3/4:ℝ)*2 = 3/2 by norm_num,mul_pow,← pow_mul,
      mul_comm m]
    linarith only [ht,hb,ha]
  have hh := Real.rpow_le_rpow (by positivity) he timePower_pos.le
  rw [← Real.rpow_natCast_mul (by positivity),
    show ((32:ℕ):ℝ)*timePower = 1 by norm_num [timePower],Real.rpow_one] at hh
  apply (ENNReal.ofReal_le_ofReal hh).trans_eq
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_ofNat]
  rfl

def timedEvent (F : Query) (z : Point) (m : ℕ) :=
  toMeasurable storm {ω | reported F z m (raw ω)}

def timePrice (F : Query) (z : Point) (m : ℕ) :=
  (timedEvent F z m).indicator (fun _ => 2 * ratio^m * 2^m)

theorem timePrice_meas (F z m) : Measurable (timePrice F z m) :=
  measurable_const.indicator (measurableSet_toMeasurable _ _)

variable {F : Query} {z : Point} {M : ℝ≥0∞}

theorem timePrice_bound
    (h : ∀ m, storm {ω | reported F z m (raw ω)} * 2^m ≤ M) :
    (∫⁻ ω, ∑' m, timePrice F z m ω ∂storm) ≤ binFactor * M := by
  rw [lintegral_tsum fun m => (timePrice_meas _ _ m).aemeasurable,
    binFactor,← ENNReal.tsum_geometric,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro m
  unfold timePrice timedEvent
  rw [lintegral_indicator (measurableSet_toMeasurable _ _),setLIntegral_const,
    measure_toMeasurable,mul_assoc,mul_comm ((2:ℝ≥0∞)^m)]
  exact mul_le_mul_right (h m) _

theorem timePrice_covers {ω : Sample} {p : Atom}
    (hw : Mention F z (raw ω) p) (hp : 0 ≤ p.2) :
    timeWeight p.2 ≤ ∑' m, timePrice F z m ω := by
  obtain ⟨m,h₁,h₂⟩ := assigned_bin p.2 hp
  refine le_trans ?_ (ENNReal.le_tsum m)
  have he : ω ∈ timedEvent F z m := subset_toMeasurable _ _ ⟨p,hw,h₁,h₂.le⟩
  rw [timePrice,indicator_of_mem he]
  exact bin_power hp h₂.le

variable {n : ℕ} {R : Rule n} {t : RowT n → ℝ}

def Rule.Records (R : Rule n) (z : Point) (t : RowT n → ℝ) (F : Query) :=
  ∀ X, RegularRain (arena z) plane (X ∩ space plane) →
    ∀ q, R q (X ∩ space plane) → ∃ p, Mention F z X p ∧ t q = p.2

def moment (R : Rule n) (t : RowT n → ℝ) := average R id (timeWeight ∘ t)

theorem moment_from_bins (hR : R.Borel) (hl : R.Local z) (ht : Measurable t)
    (hr : R.Records z t F)
    (h : ∀ m, storm {ω | reported F z m (raw ω)} * 2^m ≤ M) :
    moment R t ≤ cap n * binFactor * M := by
  rw [moment,average_transfer hR measurable_id (timeWeight_meas.comp ht),mul_assoc]
  refine le_trans ?_ (mul_le_mul_right (timePrice_bound h) (cap n))
  rw [← lintegral_const_mul' _ _ (cap_finite n)]
  apply lintegral_mono_ae
  filter_upwards [plane_regular z] with ω hx
  apply tally_le hx hl
  intro q hq
  obtain ⟨p,hp,he⟩ := hr _ hx q hq
  rw [id,Function.comp_apply,he]
  exact timePrice_covers hp (hp.time hx).le

theorem Estimable.moment_bound {α : Type} {Q : (α → ℝ) → Query}
    {B : (α → ℝ) → ℝ≥0∞} (h : Estimable Q B) (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ w, Tiny w ε → ∀ z (R : Rule n) t, R.Borel → R.Local z → Measurable t →
      R.Records z t (Q w) → moment R t ≤ C * B w := by
  obtain ⟨ε,he,C,hC,hb⟩ := h.all_bins
  refine ⟨ε,he,cap n * binFactor * C,ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (cap_finite n) binFactor_finite) hC,?_⟩
  intro w hw z R t hR hl ht hr
  rw [mul_assoc (cap n*binFactor)]
  exact moment_from_bins hR hl ht hr (hb w hw z).2.1

end RsaFormal.ForceFront.DiskDecision
