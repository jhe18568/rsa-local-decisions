import SoftShelteringPoissonRain.Positive.Precision

/-! # Vanishing remaining opportunity and the exact zero-time convention -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

variable {S : Scene} {Ω C : Set Pose} {z : Point} {r d t ε : ℝ}

theorem waiting_limit (h : Setup S Ω C z r d) :
    Tendsto (fun t => (old Ω t).real {ω | waiting S C ω}) atTop (nhds 0) := by
  let U := {S with F := Ω ∩ around z (r+d), bounded := around_bounded h.turns _ _,
                   borel := h.domain.inter (around_meas _ _)}
  have hs : C ⊆ U.F := subset_inter h.subset (h.encloses.trans (around_mono
    (le_add_of_nonneg_right h.distance)))
  have hg : Shield U Ω C := by
    intro p hp q hq hc
    refine ⟨hq,(euclid_tri _ p.2 _).trans ?_⟩
    rw [add_comm]
    exact add_le_add (h.encloses hp) (h.reach (sym S hc))
  have hv := vanishing (S := U) h.domain (show U.F ⊆ Ω from inter_subset_left) h.target hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
    (fun _ => measureReal_nonneg) ?_
  intro t
  dsimp only
  rw [now,expect_event _ _ (open_meas U h.target)]
  apply ENNReal.toReal_mono (measure_ne_top (old Ω t) _)
  apply measure_mono_ae
  filter_upwards [old_regular U h.domain t] with x hx
  intro hw
  have he : positions S (raw x) = positions U (raw x) :=
    congrArg (Prod.fst '' ·) (winners_eq (S := S) (U := U) rfl _)
  have hf : leftOver S C (positions S (raw x)) ⊆ C ∩ free U (seen U (raw x)) := by
    rw [he]
    exact fun p hp => ⟨hp.1,hs hp.1,fun q hq =>
      (allowed_mem _ _ _).mp hp.2 q ((position_mem hx ((seen_legal hx).1 _ hq)).mpr hq)⟩
  change 0 < U.window.μ (C ∩ free U (seen U (raw x)))
  rw [local_measure (inter_subset_left.trans hs)]
  exact lt_of_lt_of_le hw.2 (measure_mono hf)

theorem zero_time (S : Scene) (Ω C) :
    hitProb S Ω C 0 = 0 ∧ emptyProb S Ω C 0 = 1 := by
  have he : hitEvent S Ω C 0 = ∅ := by ext; simp [hitEvent,eventAt]
  simp [hitProb,emptyProb,he]

theorem exact_stop (P : Panel) {F : Frame} (hf : F.Fits P.S.K) (ht : 0 < t) (hε : 0 < ε) :
    let q := fun n => P.plan n hf ht ε
    let p := fun n => P.values n (q n)
    let a := hitProb P.S P.Ω P.C ⊤
    ∃ n, (q n).accept (p n) ε ∧ (∀ j < n, ¬ (q j).accept (p j) ε) ∧
      (p n).containsBoth (q n).spatialError a (a - hitProb P.S P.Ω P.C (ENNReal.ofReal t)) :=
  P.first_stop hf ht hε _ (fun _ => Report.exact_data _ hε)

end RsaFormal.ForceFront.Positive
