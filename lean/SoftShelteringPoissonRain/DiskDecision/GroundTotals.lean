import SoftShelteringPoissonRain.DiskDecision.PeakPrices

/-! # The entire ground test on a small-area layer is controlled by observable peak sums -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


def middlePoint : Point := (1/2,1/2)

def peakPrice (d : Bool) (s h : ℝ) (ω : Sample) :=
  if d then ENNReal.ofReal (8*π) *
    (diameterTotal middlePoint s h (raw ω) + distanceTotal middlePoint s h (raw ω))
  else peakCount middlePoint s h (raw ω)

theorem peakPrice_meas (d s h) : Measurable (peakPrice d s h) := by
  cases d
  · exact peakCount_meas _ _ _
  · exact measurable_const.mul ((diameterTotal_meas _ _ _).add (distanceTotal_meas _ _ _))

theorem groundMass_le (d X) : groundMass d X ≤ 1 := by
  refine (lintegral_indicator_one_le _).trans ?_
  rw [Measure.restrict_apply' (padded_meas _),← padded_unit]
  exact measure_mono inter_subset_right

variable {s h : ℝ} {ω : Sample}

theorem ground_live (hr : RegularRain (arena middlePoint) plane (raw ω))
    (hh : Small h) (hm : mass middlePoint (raw ω ∩ byTime s) < π/16*h^2) :
    groundMass false (raw ω ∩ byTime s) ≤ peakPrice false s h ω := by
  let X := raw ω ∩ byTime s
  have hx : RegularRain (arena middlePoint) plane X := hr.sub inter_subset_left
  by_cases he : ∃ u ∈ padded 0, test u false X
  · obtain ⟨u,hu,ht⟩ := he
    obtain ⟨x,h₁,h₂⟩ := active_center (move_scene hx u) ht
    have hz : euclid u middlePoint ≤ 1 := unit_in hu
    have he : euclid x middlePoint ≤ 5/2 :=
      (euclid_tri _ u _).trans (by linarith)
    obtain ⟨D,_⟩ := visible_hole (strict_transfer middlePoint h₂) he
    obtain ⟨P,hp⟩ := representatives hx hh (low_of_mass hh hm)
    have hp' := hp.priced hr D
    refine (groundMass_le _ _).trans ?_
    exact ENNReal.le_tsum (f := fun _ => 1) (⟨_,hp'⟩ : ↥(peaks middlePoint s h (raw ω)))
  · have h' : {u | test u false X} ∩ padded 0 = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun u h => he ⟨u,h.2,h.1⟩
    refine (lintegral_indicator_one_le _).trans ?_
    rw [Measure.restrict_apply' (padded_meas _),h',measure_empty]
    exact bot_le

theorem ground_pending (hr : RegularRain (arena middlePoint) plane (raw ω))
    (hh : Small h) (hm : mass middlePoint (raw ω ∩ byTime s) < π/16*h^2) :
    groundMass true (raw ω ∩ byTime s) ≤ peakPrice true s h ω := by
  have hx : RegularRain (arena middlePoint) plane (raw ω ∩ byTime s) := hr.sub inter_subset_left
  have hl := low_of_mass hh hm
  let := (holes_finite hx hh hl).fintype
  obtain ⟨P,hp,_,hg⟩ := ground_integral hx hh hl unit_in (padded_meas _)
  refine hg.trans ?_
  have hf := diameter_sum hr hp hh hm
  have hs := distance_total hr hp
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add
    (Finset.sum_nonneg fun D _ => (hp.span hh D).1)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => euclid_nn _ _)]
  exact mul_le_mul_right (add_le_add hf hs) _

/-- Both peak and hole tests are made at the deterministic time s,
with real winners tested through s. The change from the strict to
the inclusive cut costs a single null set at each s. -/
theorem ground_prices (d : Bool) (s) :
    ∀ᵐ ω ∂law plane, ∀ h : ℝ, Small h → squareMass (past s (raw ω)) < π/16*h^2 →
      groundMass d (past s (raw ω)) ≤ peakPrice d s h ω := by
  filter_upwards [regular (arena middlePoint) plane_meas,Saturation.cutoff plane s] with ω hr hc
  intro h hh hm
  have hz : middlePoint ∈ padded 0 := by norm_num [middlePoint,padded]
  have h' := mass_le_square hz (cut (earlier s) ω)
  rw [raw_cut] at h'
  have hu : mass middlePoint (past s (raw ω)) < π/16*h^2 := h'.trans_lt hm
  rw [hc] at hu ⊢
  cases d
  · exact ground_live hr hh hu
  · exact ground_pending hr hh hu

end RsaFormal.ForceFront.DiskDecision
