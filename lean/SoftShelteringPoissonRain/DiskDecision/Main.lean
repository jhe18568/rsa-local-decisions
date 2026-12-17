import SoftShelteringPoissonRain.DiskDecision.AreaRoute
import SoftShelteringPoissonRain.DiskDecision.BeltFourth
import SoftShelteringPoissonRain.DiskDecision.Capped
import SoftShelteringPoissonRain.DiskDecision.Conditioned
import SoftShelteringPoissonRain.DiskDecision.ContactBoundary
import SoftShelteringPoissonRain.DiskDecision.DistanceNeeded
import SoftShelteringPoissonRain.DiskDecision.Matched
import SoftShelteringPoissonRain.DiskDecision.PlanarRain
import SoftShelteringPoissonRain.DiskDecision.WallLimit

/-! # Waiting and binary prediction at a prescribed point of the empty-start planar disk process -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


local notation "P" => Measure.real (law plane)

/-- The input has unit intensity on space and positive time, and no
physical marks. A single conull set for each z suffices at every time.
The same greedy rule underlies actual hits and both stopping times. -/
theorem disk_process (z : Point) :
    Projected.PoissonCounts (law plane) planarIntensity (fun ω => planeTrace (raw ω)) ∧
    IsStoppingTime planarFiltration.rightCont (planarTime z) ∧
    ∀ᵐ ω ∂law plane,
      (∀ u ∈ planeTrace (raw ω), u ∈ acceptedTrace z (planeTrace (raw ω)) ↔
        ∀ v ∈ acceptedTrace z (planeTrace (raw ω)), v.2 < u.2 → 1 ≤ euclid u.1 v.1) ∧
      planarTime z ω = decisionAt z ω ∧
      IsLeast {t : ℝ | 0 ≤ t ∧ centerForecast z t ω ∉ Ioo (0:ℝ) 1} (decisionAt z ω).toReal ∧
      decisionAt z ω ≤ materialTime z ω ∧ materialTime z ω < ⊤ ∧ materialTime z ω ≤ tau z ω ∧
      ∀ t : ℝ, 0 ≤ t →
        (ENNReal.ofReal t < tau z ω ↔
          ¬ ∃ p ∈ acceptedTrace z (planeTrace (raw ω)), euclid p.1 z < 1/2 ∧ p.2 ≤ t) ∧
        (decisionAt z ω ≤ ENNReal.ofReal t ↔
          (query z).sure (through z t (raw ω)) = (query z).upper (through z t (raw ω))) ∧
        (ENNReal.ofReal t < materialTime z ω ↔ 0 < (query z).v (through z t (raw ω))) := by
  refine ⟨planar_counts,planar_stopping _,?_⟩
  filter_upwards [regular (arena z) plane_meas,planar_first z,planar_hit z,decision_rule z,
    material_order z,material_finite z] with ω hr hp hh hd ho hf
  exact ⟨fun _ hu => planar_rule hr hu,hp.1,hp.1 ▸ hp.2,ho.1,hf,ho.2.1,
    fun t ht => ⟨hh t ht,hd.2 t ht,material_path hr ht⟩⟩

theorem disk_wait :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t₀, 0 < t₀ → ∃ b : ℝ, 0 < b ∧
      ∀ z T, max 1 t₀ ≤ T →
        b / √T ≤ P (joint z t₀ T) ∧ P (joint z t₀ T) ≤ P (promised z T) ∧
        P (promised z T) ≤ deficit z T ∧ deficit z T = P (waitingHit z T) ∧
        deficit z T ≤ P (liveAt z T) ∧ P (liveAt z T) ≤ C / √T ∧
        P {ω | ENNReal.ofReal T < decisionAt z ω} = P (pending z T) ∧
        P (pending z T) ∈ Icc (c / T) (C / T) := by
  obtain ⟨c,D,hc,hD,h⟩ := decision_bounds
  obtain ⟨B,hB,g⟩ := wait_bounds
  refine ⟨c,D+B,hc,add_pos hD hB,fun t₀ ht₀ => ?_⟩
  obtain ⟨b,hb,f⟩ := g t₀ ht₀
  refine ⟨b,hb,fun z T hT => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := f z T hT
  have ht := zero_le_one.trans (le_of_max_le_left hT)
  obtain ⟨he,hl,hu⟩ := h z T (le_of_max_le_left hT)
  exact ⟨h₁,h₂,h₃,(waiting_mass z ht).symm,h₄,h₅.trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_left hD.le) (sqrt_nonneg _)),
    he,hl,hu.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hB.le) ht)⟩

/-- The unmarked past includes the rejected proposals. Either fixed
tie convention on the accepted centers attains the same minimum.
The coupled event uses two actual terminal decisions. -/
theorem prediction_at (z : Point) {T : ℝ} (ht : 0 ≤ T) :
    let p := probabilityGiven (planarHistory T) (finalHit z)
    IsLeast {r | ∃ d : Sample → Bool, Measurable[planarHistory T] d ∧
      P {ω | d ω ≠ truth z ω} = r} (bayesRisk z T) ∧
    (∀ tie, Measurable[centerInfo z T] (centersHalf z T tie) ∧
      binaryError z (centersHalf z T tie) = bayesRisk z T) ∧
    bayesRisk z T = (∫ ω, min (p ω) (1-p ω) ∂law plane) ∧
    disagreement z T = coupled.real
      {w | truth z (world T true w) ≠ truth z (world T false w)} ∧
    disagreement z T = 2 * (∫ ω, p ω * (1-p ω) ∂law plane) ∧
    bayesRisk z T ≤ disagreement z T ∧ disagreement z T ≤ 2 * bayesRisk z T ∧
    2 * bayesRisk z T ≤ P (pending z T) := by
  obtain ⟨ha,hb,hh⟩ := planar_minimum z ht
  exact ⟨ha,fun tie => ⟨centersHalf_meas z T tie,centersHalf_optimal z ht tie⟩,hb,
    opposite_bits _ _,hh,prediction_chain z ht⟩

/-- Positive lower bounds, measurability and divergence use no matching upper estimate. -/
theorem prediction_lower (z : Point) :
    Measurable (bayesRisk z) ∧ Measurable (disagreement z) ∧
    0 < bandConstant 1 / 576 ∧
    (∀ T, 1 ≤ T → (bandConstant 1 / 576)/T ≤ bayesRisk z T ∧
      (bandConstant 1 / 576)/T ≤ disagreement z T) ∧
    (∫⁻ t in Ioi (1:ℝ), ENNReal.ofReal (bayesRisk z t)) = ⊤ ∧
    (∫⁻ t in Ioi (1:ℝ), ENNReal.ofReal (disagreement z t)) = ⊤ :=
  ⟨bayesRisk_meas _,disagreement_meas _,div_pos (bandConstant_pos zero_lt_one) (by norm_num),
    fun _ h => prediction_floor z h,prediction_diverges z⟩

end RsaFormal.ForceFront.DiskDecision
