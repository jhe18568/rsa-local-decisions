import SoftShelteringPoissonRain.Rods.GapIntegral

/-! # The count measure of actual adjacent live gaps per unit ground length -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real


open Pocket (arrivals)

def listedGaps (z : ℝ) (B : Set ℝ) (X : Sky) :=
  {p : ℝ × ℝ | Gap X p.1 p.2 ∧ p.1 ∈ Ioo (z-1) z ∧ 0 < p.2 ∧ p.2 ∈ B}

def listedTest (B : Set ℝ) := B ×ˢ Ioo (0:ℝ) 1

def measuredGap (z : ℝ) (d : ℝ × ℝ) := (z-d.1+1,slack d)

variable {X : Sky} {z a u t : ℝ} {B : Set ℝ}

theorem Gap.flanking (h : Gap X a u) (ha : a ∈ Ioo (z-1) z) (hu : 0 < u) :
    Nearest z X (z-a+1) (a+1+u-z) := by
  obtain ⟨p,hp,h₁⟩ := h.left
  obtain ⟨q,hq,h₂⟩ := h.right
  refine ⟨by linarith [ha.2],by linarith [ha.1],⟨p,hp,by linarith⟩,
    ⟨q,hq,by linarith⟩,?_⟩
  intro w hw
  rcases h.adjacent w hw with he|he
  · left; linarith
  · right; linarith

theorem listed_key {p} (h : p ∈ listedGaps z B X) :
    p = measuredGap z (flanks z X) ∧ flanks z X ∈ liveDomain ∧
      toGap (flanks z X) ∈ listedTest B := by
  obtain ⟨hg,⟨hl,hr⟩,hu,hb⟩ := h
  rw [(hg.flanking ⟨hl,hr⟩ hu).values_eq]
  refine ⟨?_,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · ext <;> simp only [measuredGap,slack] <;> ring
  all_goals simp only [toGap,slack]; first | linarith |
    rwa [show z-p.1+1+(p.1+1+p.2-z)-2 = p.2 by ring]

theorem listed_singleton {d : ℝ × ℝ} (hn : Nearest z X d.1 d.2) :
    (listedGaps z B X).ncard = if d ∈ liveDomain ∧ toGap d ∈ listedTest B then 1 else 0 := by
  have he : flanks z X = d := hn.values_eq
  split
  · rename_i h
    have hv : measuredGap z d ∈ listedGaps z B X := by
      refine ⟨hn.gap,?_,sub_pos.mpr h.1.2.2,h.2.1⟩
      obtain ⟨h₁,h₂⟩ := h.2.2
      change 0 < d.1-1 at h₁
      change d.1-1 < 1 at h₂
      constructor <;> dsimp [measuredGap] <;> linarith
    have hs : listedGaps z B X = {measuredGap z d} :=
      eq_singleton_iff_unique_mem.mpr ⟨hv,fun p hp => (listed_key hp).1.trans
        (congrArg _ he)⟩
    rw [hs,ncard_singleton]
  · rename_i h
    have hs : listedGaps z B X = ∅ := eq_empty_of_forall_notMem fun p hp =>
      h (he ▸ (listed_key hp).2)
    rw [hs,ncard_empty]

theorem listed_ae (z : ℝ) (B : Set ℝ) (ht : 0 < t) :
    (fun ω => ((listedGaps z B (raw (arrivals t ω))).ncard : ℝ≥0∞)) =ᵐ[storm]
      (gapEvent z t (listedTest B)).indicator (1 : Sample → ℝ≥0∞) := by
  filter_upwards [nearest_ae z ht,observed_cut t] with ω hn he
  have hu : raw (arrivals t ω) = past t (raw ω) := he.trans (raw_cut _ _)
  rw [hu,listed_singleton (d := distances z t ω) hn]
  split <;> rename_i h <;> simp [gapEvent,indicator,h]

theorem gapEvent_meas (z t) {A : Set (ℝ × ℝ)} (ha : MeasurableSet A) :
    MeasurableSet (gapEvent z t A) :=
  (liveDomain_meas.preimage (distances_meas z t)).inter
    (ha.preimage (toGap_meas.comp (distances_meas z t)))

/-- Gaps of length 1+u, u positive, with their left *ground* endpoint
in any given unit interval. The observation uses the inclusive cut. -/
theorem gap_intensity (z : ℝ) (ht : 0 < t) (hb : MeasurableSet B) :
    AEMeasurable (fun ω => ((listedGaps z B (raw (arrivals t ω))).ncard : ℝ≥0∞)) storm ∧
    (∫⁻ ω, ((listedGaps z B (raw (arrivals t ω))).ncard : ℝ≥0∞) ∂storm) =
      ∫⁻ u in B ∩ Ioi (0:ℝ), ENNReal.ofReal (t^2 * F t * exp (-(u*t))) := by
  have hm : MeasurableSet (listedTest B) := hb.prod measurableSet_Ioo
  have he := gapEvent_meas z t hm
  refine ⟨(measurable_one.indicator he).aemeasurable.congr (listed_ae z B ht).symm,?_⟩
  rw [lintegral_congr_ae (listed_ae z B ht),lintegral_indicator_one he,
    ground_weight z ht hm,← setLIntegral_indicator hb]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu' : 0 < u := hu
  by_cases hh : u ∈ B
  · have h : groundPart (listedTest B) u = Ioo 0 1 := by
      ext x
      exact ⟨fun h => h.1.2,fun h => ⟨⟨hh,h⟩,h.1,by linarith [h.2]⟩⟩
    rw [h,volume_Ioo,sub_zero,ENNReal.ofReal_one,mul_one,indicator_of_mem hh]
    rfl
  · have h : groundPart (listedTest B) u = ∅ := eq_empty_of_forall_notMem fun _ h => hh h.1.1
    rw [h,measure_empty,mul_zero,indicator_of_notMem hh]

end RsaFormal.ForceFront.Rods
