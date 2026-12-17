import SoftShelteringPoissonRain.Pocket.Information

/-! # A single version of the forecast at every nonnegative time -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {z : Point} {t : ℝ} {x : Sample}

/-- A hit already on record has probability one. Otherwise restart
on the accepted poses with a fresh unit rain whose clock starts at zero. -/
def replayChance (z : Point) (X : Sky) : ℝ :=
  if struck (arena z) (query z).C X then 1
  else (query z).chance plane 0 (positions (arena z) X)

def forecast (z : Point) (t : ℝ) (ω : Sample) : ℝ :=
  replayChance z (raw (arrivals t ω))

def uncertain (z : Point) (t : ℝ) := {ω | forecast z t ω ∈ Ioo (0:ℝ) 1}

theorem replayChance_meas (z) : Measurable (fun x => replayChance z (raw x)) :=
  Measurable.ite (struck_meas (arena z) (query z).meas)
    measurable_const ((query z).chance_meas plane 0)

theorem forecast_joint (z) : Measurable (fun p : ℝ × Sample => forecast z p.1 p.2) :=
  (replayChance_meas z).comp arrivals_joint

theorem forecast_bounds (z t ω) : forecast z t ω ∈ Icc (0:ℝ) 1 := by
  unfold forecast replayChance
  split
  · exact ⟨zero_le_one,le_rfl⟩
  · exact (query z).chance_bounds _ _ _

theorem forecast_adapted (z t) : Measurable[poseInfo z t] (forecast z t) := by
  let f := fun U : Set Pose =>
    if ∃ p ∈ U, p ∈ (query z).C then (1:ℝ) else (query z).chance plane 0 U
  let g := fun ω => positions (arena z) (raw (arrivals t ω))
  have he : forecast z t = f ∘ g := by
    ext ω
    have hh (X : Sky) : struck (arena z) (query z).C X ↔
        ∃ p ∈ positions (arena z) X, p ∈ (query z).C :=
      ⟨fun ⟨p,hp,hc⟩ => ⟨_,⟨p,hp,rfl⟩,hc⟩,by rintro ⟨_,⟨p,hp,rfl⟩,hc⟩; exact ⟨p,hp,hc⟩⟩
    simp only [forecast,replayChance,f,g,Function.comp_apply,hh]
  intro B hb
  have hm := (forecast_joint z).comp (measurable_prodMk_left (x := t))
  refine ⟨f ⁻¹' B,?_,by rw [he]; rfl⟩
  change MeasurableSet ((f ∘ g) ⁻¹' B)
  rw [← he]
  exact hb.preimage hm

theorem uncertain_meas (z t) : MeasurableSet[poseInfo z t] (uncertain z t) :=
  measurableSet_Ioo.preimage (forecast_adapted z t)

theorem restart_clock (z) (ht : 0 ≤ t) (U) :
    (query z).chance plane 0 U = (query z).chance plane t U :=
  (renewed (arena z) plane_meas (query z).meas le_rfl U).trans
    (renewed (arena z) plane_meas (query z).meas ht U).symm

theorem replay_fate (ht : 0 ≤ t) (hx : raw x ⊆ earlier t)
    (hr : RegularRain (arena z) plane (raw x)) :
    (replayChance z (raw x) = 1 ↔ seen (arena z) (raw x) ∈ (query z).I ∪ (query z).G) ∧
    (replayChance z (raw x) = 0 ↔ seen (arena z) (raw x) ∈ (query z).L) ∧
    (replayChance z (raw x) ∈ Ioo (0:ℝ) 1 ↔ seen (arena z) (raw x) ∈ (query z).A) := by
  have hf := (query z).fixed_fate plane_meas (enclosing_query z) ht hx hr
  rw [replayChance,restart_clock z ht,← (query z).hit_seen hr]
  by_cases h : (query z).hit (seen (arena z) (raw x))
  · simp [h,Zone.I,Zone.L,Zone.A,(query z).hit_closed h]
  · simp only [mem_union,Zone.I,Zone.L,mem_ofPred_eq,h,not_false_eq_true,
      true_and,false_or,mem_Ioo]
    exact ⟨hf.2.1.symm,hf.1,hf.2.2.symm⟩

/-- This holds simultaneously on each regular trajectory. Moving the
restart clock to t+1 admits the mark at t without changing its pose. -/
theorem classify_forecast {ω : Sample} (h : RegularRain (arena z) plane (raw ω)) (ht : 0 ≤ t) :
    (forecast z t ω = 1 ↔ through z t (raw ω) ∈ (query z).I ∪ (query z).G) ∧
    (forecast z t ω = 0 ↔ through z t (raw ω) ∈ (query z).L) ∧
    (ω ∈ uncertain z t ↔ through z t (raw ω) ∈ (query z).A) := by
  have hh : raw (arrivals t ω) = raw ω ∩ byTime t := raw_cut _ _
  have hs : raw (arrivals t ω) ⊆ earlier (t+1) := fun p hp =>
    (show p.2 ≤ t from (hh.subset hp).2).trans_lt (lt_add_one t)
  have hf := replay_fate (by linarith : 0 ≤ t+1) hs (h.sub (hh.subset.trans inter_subset_left))
  rw [show seen (arena z) (raw (arrivals t ω)) = through z t (raw ω) by
    rw [hh,seen_inclusive h]] at hf
  exact hf

end RsaFormal.ForceFront.Pocket
