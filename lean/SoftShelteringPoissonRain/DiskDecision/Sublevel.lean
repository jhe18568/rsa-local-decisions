import SoftShelteringPoissonRain.DiskDecision.Competing

/-! # Uniform low-mass probabilities for the actual prefix of the wall-free plane -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {h s : ℝ} {z : Point} {d : Bool}

def lowMass (z : Point) (d : Bool) (h : ℝ) (X : Sky) :=
  test z d X ∧ mass z X < π/16*h^2

theorem low_meas (z d h) : MeasurableSet {ω | lowMass z d h (raw ω)} :=
  (test_meas _ _).inter (measurableSet_lt (area_meas _) measurable_const)

theorem low_transfer (z d h s) :
    (old plane s).real {ω | lowMass z d h (raw ω)} =
      storm.real {ω | lowMass z d h (before s (raw ω))} := by
  have hp : MeasurePreserving (cut (space plane)) storm (law plane) := by
    rw [← spatial_law plane_meas]
    exact cut_law_raw _ (plane_meas.preimage measurable_fst)
  have hs : MeasurePreserving (cut (Saturation.earlier s)) (law plane) (old plane s) :=
    cut_law_raw _ (earlier_meas _)
  rw [measureReal_def,← (hs.comp hp).measure_preimage (low_meas z d h).nullMeasurableSet]
  simp only [preimage,Function.comp_apply,raw_cut,before,past,measureReal_def,mem_ofPred_eq]

theorem low_live (z : Point) (s : ℝ) (hh : Small h) :
    (old plane s).real {ω | lowMass z false h (raw ω)} ≤
      storm.real (hasPeak z h (fun _ _ => True)) := by
  rw [low_transfer]
  apply cost_mono
  filter_upwards [plane_regular z] with ω hr he
  have hu : RegularRain (arena z) plane (before s (raw ω)) := hr.sub inter_subset_left
  obtain ⟨x,hx,hs⟩ := active_center hu he.1
  obtain ⟨p,r,a,w,hp,hh',_⟩ := from_center hu hh he.2 hs (by linarith)
  exact ⟨s,p,r,a,w,hp,hh',trivial⟩

theorem low_pending (z : Point) (s : ℝ) (hh : Small h) :
    (old plane s).real {ω | lowMass z true h (raw ω)} ≤
      storm.real (crossesAlone z h) + storm.real (crossesPair z h) := by
  rw [low_transfer]
  refine le_trans (cost_mono ?_) (measureReal_union_le _ _)
  filter_upwards [plane_regular z] with ω hr he
  have hu : RegularRain (arena z) plane (before s (raw ω)) := hr.sub inter_subset_left
  exact (from_pending hu hh he.2 he.1).imp (fun hc => ⟨s,he.2.le,hc⟩) (fun hc => ⟨s,hc⟩)

def degree (d : Bool) : ℕ := if d then 2 else 1

theorem small_mono {a b : ℝ} (hh : Small b) (h : a ∈ Ioc (0:ℝ) b) : Small a :=
  ⟨⟨h.1,h.2.trans hh.1.2⟩,(mul_le_mul_of_nonneg_left (sqrt_le_sqrt h.2) slope_nn).trans hh.2⟩

theorem local_sublevel (d : Bool) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ z s h, h ∈ Ioc 0 ε →
      (old plane s).real {ω | lowMass z d h (raw ω)} ≤ C*h^degree d := by
  obtain ⟨a,ha⟩ := small_exists
  cases d
  · obtain ⟨C,hC,h⟩ := single_price
    refine ⟨a,C,ha.1.1,hC,fun z s h' hh => ?_⟩
    rw [show degree false = 1 from rfl,pow_one]
    exact (low_live z s (small_mono ha hh)).trans (h z h' hh.1.le)
  · obtain ⟨u,C,hu,hC,h⟩ := crossing_price
    obtain ⟨v,D,hv,hD,h'⟩ := competing_price
    refine ⟨min a (min u v),C+D,lt_min ha.1.1 (lt_min hu hv),add_pos hC hD,?_⟩
    intro z s b hb
    obtain ⟨he,hf⟩ := le_min_iff.mp hb.2
    obtain ⟨h₁,h₂⟩ := le_min_iff.mp hf
    rw [add_mul]
    exact (low_pending z s (small_mono ha ⟨hb.1,he⟩)).trans
      (add_le_add (h _ _ ⟨hb.1,h₁⟩) (h' _ _ ⟨hb.1,h₂⟩))

/-- Uniform in the deterministic cut, including zero. -/
theorem sublevel (d : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ z s h, 0 < h →
      (old plane s).real {ω | lowMass z d h (raw ω)} ≤ C*h^degree d := by
  obtain ⟨ε,C,hε,hC,hb⟩ := local_sublevel d
  refine ⟨C+1/ε^degree d,by positivity,fun z s h hh => ?_⟩
  rcases le_total h ε with hl|hl
  · exact (hb z s h ⟨hh,hl⟩).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
  · refine measureReal_le_one.trans ?_
    have ht := pow_le_pow_left₀ hε.le hl (degree d)
    rw [add_mul,div_mul_eq_mul_div,one_mul]
    exact le_add_of_nonneg_of_le (by positivity) ((le_div_iff₀ (by positivity)).mpr
      (by rwa [one_mul]))

end RsaFormal.ForceFront.DiskDecision
