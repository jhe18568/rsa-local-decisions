import SoftShelteringPoissonRain.Rods.GapLaw

/-! # The still uncovered but guaranteed event at a prescribed early cut -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real


open Pocket (byTime arrivals)

def waiting (z t : ℝ) :=
  {ω | decisionAt z ω ≤ ENNReal.ofReal t ∧ ENNReal.ofReal t < oldClock z ω}

def waitUntil (z t T : ℝ) :=
  waiting z t ∩ {ω | ENNReal.ofReal T < tick (z-1) z ω}

def sureDomain := {p ∈ liveDomain | p.1 < 2 ∧ p.2 < 1}

theorem waiting_meas (z t) : MeasurableSet (waiting z t) :=
  (measurableSet_le (decision_meas z) measurable_const).inter
    (measurableSet_lt measurable_const (old_meas z))

theorem waitUntil_meas (z t T) : MeasurableSet (waitUntil z t T) :=
  (waiting_meas _ _).inter (measurableSet_lt measurable_const (tick_meas _ _))

theorem sureDomain_meas : MeasurableSet sureDomain :=
  liveDomain_meas.inter ((measurableSet_lt measurable_fst measurable_const).inter
    (measurableSet_lt measurable_snd measurable_const))

variable {X : Sky} {z l r t : ℝ}

theorem Nearest.gap (h : Nearest z X l r) : Gap X (z-l+1) (l+r-2) := by
  obtain ⟨p,hp,h₁⟩ := h.left
  obtain ⟨q,hq,h₂⟩ := h.right
  refine ⟨⟨p,hp,by linarith⟩,⟨q,hq,by linarith⟩,?_⟩
  intro w hw
  rcases h.outside w hw with he|he
  · left; linarith
  · right; linarith

theorem Nearest.active (h : Nearest z X l r) (hc : clean z X) :
    Rods.active z X ↔ (l,r) ∈ liveDomain := by
  have he : l > 1 → (Rods.active z X ↔ 0 < l+r-2) := by
    intro hl
    have hh := h.gap.live_iff (x := l-1)
      ⟨by linarith,by linarith [h.right_pos]⟩
    rwa [show z-l+1+(l-1) = z by ring] at hh
  constructor
  · intro ha
    obtain ⟨p,hp,hp'⟩ := h.left
    have hl : 1 < l := by
      by_contra! hn
      have hh : l < 1 := hn.lt_of_ne fun h' => (hc p hp.1).2.1 (by linarith)
      exact hit_closed (hit_iff.mpr ⟨p,hp,by linarith,by linarith [h.left_pos]⟩) ha
    exact ⟨hl,h.right_pos,sub_pos.mp ((he hl).mp ha)⟩
  · rintro ⟨hl,_,hb⟩
    exact (he hl).mpr (sub_pos.mpr hb)

theorem Nearest.pending (h : Nearest z X l r) (hl : 1 < l) :
    undecided z X ↔ 2 ≤ l ∨ 1 ≤ r := by
  have ha := h.window (a := 2) (b := 0) (by norm_num) le_rfl
  have hb := h.window (a := 1) (b := 1) zero_le_one zero_le_one
  rw [add_zero] at ha
  rw [undecided,ha,hb,and_iff_left h.right_pos.le,and_iff_right hl.le]

theorem Nearest.sure (h : Nearest z X l r) (hc : clean z X) :
    (Rods.active z X ∧ ¬ undecided z X) ↔ (l,r) ∈ sureDomain := by
  rw [h.active hc]
  exact and_congr_right fun hv => by
    rw [h.pending hv.1,not_or,not_le,not_le]

theorem old_choice (z) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂storm, ω ∈ waiting z t ↔ active z (past t (raw ω)) ∧ ¬ undecided z (past t (raw ω)) := by
  filter_upwards [good,decision_rule z,observed_cut t] with ω h hd he
  rw [waiting,mem_ofPred_eq,← not_lt,(hd _ ht).1,old_path h z ht,he,raw_cut]
  exact and_comm

theorem waiting_distances (z) (ht : 0 < t) :
    waiting z t =ᵐ[storm] distances z t ⁻¹' sureDomain := by
  filter_upwards [clean_ae z,old_choice z ht.le,nearest_ae z ht] with ω hc he hn
  exact propext (he.trans (hn.sure (hc.sub inter_subset_left)))

/-- The old clock has not stopped and the coverage probability conditional
on the actual proposal history is one. -/
theorem waiting_forecast (z) (ht : 0 ≤ t) :
    waiting z t =ᵐ[storm] {ω | forecast z t ω = 1 ∧ ¬ hit z (raw (arrivals t ω))} := by
  filter_upwards [forecast_class z ht,old_choice z ht,observed_cut t] with ω hf ho he
  apply propext
  rw [ho,hf.2.1,he,raw_cut]
  unfold lower past
  exact ⟨fun h => ⟨.inr h,fun hh => hit_closed hh h.1⟩,
    fun h => h.1.resolve_left h.2⟩

end RsaFormal.ForceFront.Rods
