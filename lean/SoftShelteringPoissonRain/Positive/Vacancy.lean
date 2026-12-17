import SoftShelteringPoissonRain.Positive.Window

/-! # A miss is exactly a successful exterior shielding test -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

variable {S : Scene} {Ω C : Set Pose} {X : Sky} {z : Point} {r d : ℝ} {t : ℝ≥0∞}

theorem exterior (Q : Task) (hx : Causal S X)
    (ha : eventAt S Ω C t X → Q.pass S X)
    (hv : Q = miss Ω C t z r d) (hd : Distinct X) :
    ∀ p ∈ X ∩ space Ω, p ∈ active t →
      (chosen S (X ∩ space Ω) p ↔ p ∈ Q.kept S X) := by
  subst Q
  let Q := miss Ω C t z r d
  let F := X ∩ space Ω
  let Y := X ∩ space (Ω \ C)
  have hs : Y ⊆ F := fun _ h => ⟨h.1,h.2.1⟩
  have hc : Causal S F := hx.sub inter_subset_left
  refine causal_induction hc fun p hp ih ht => ?_
  by_cases hm : p.1 ∈ C
  · have hn : p ∉ Q.kept S X := fun h => h.1.2.2 hm
    refine iff_of_false (fun hw => ?_) hn
    have hh := ha ⟨p,⟨hp,hw⟩,hm,ht⟩
    obtain ⟨q,hq,he⟩ := stops_pred hd (Q.kept_sub S X) hp.1 hn (hh.2 p hp.1 ⟨hm,ht⟩)
    exact (decision hc hp).mp hw q (hs hq.1) he
      ((ih q (hs hq.1) he (active_down ht he.1.le)).mpr hq)
  · have hp' : p ∈ Y := ⟨hp.1,hp.2,hm⟩
    change chosen S F p ↔ p ∈ Y ∧ chosen S Y p
    rw [and_iff_right hp',decision hc hp,decision (hc.sub hs) hp']
    constructor
    · exact fun h q hq he hh => h q (hs hq) he
        ((ih q (hs hq) he (active_down ht he.1.le)).mpr ⟨hq,hh⟩)
    · intro h q hq he hh
      have hw := (ih q hq he (active_down ht he.1.le)).mp hh
      exact h q hw.1 he hw.2

theorem miss_iff (hs : C ⊆ Ω) (hx : Causal S X) (hd : Distinct X) (t z r d) :
    (miss Ω C t z r d).pass S X ↔ ¬ eventAt S Ω C t X := by
  let Q := miss Ω C t z r d
  constructor
  · intro h
    rintro ⟨p,hp,hc,ht⟩
    have hw := (exterior Q hx (fun _ => h) rfl hd p hp.1 ht).mp hp.2
    exact hw.1.2.2 hc
  · intro h
    refine ⟨.inl trivial,fun p hp ha => ?_⟩
    have hh : p ∈ X ∩ space Ω := ⟨hp,hs ha.1⟩
    have hn : ¬ chosen S (X ∩ space Ω) p := fun hw => h ⟨p,⟨hh,hw⟩,ha⟩
    rw [decision (hx.sub inter_subset_left) hh] at hn
    push Not at hn
    obtain ⟨q,hq,he,hw⟩ := hn
    have hh' := (exterior Q hx (fun a => (h a).elim) rfl hd q hq
      (active_down ha.2 he.1.le)).mp hw
    exact ⟨q,hh',he.1.le,he.2⟩

theorem hit_price (S : Scene) (Ω C t z r d) :
    (hit Ω C t z r d).H S = storm (hitEvent S Ω C t) := by
  simp only [Task.H,hit_iff,hitEvent]

theorem miss_price (S : Scene) (hs : C ⊆ Ω) (t z r d) :
    (miss Ω C t z r d).H S = storm (hitEvent S Ω C t)ᶜ := by
  apply measure_congr
  filter_upwards [regular S MeasurableSet.univ] with ω h
  exact propext (miss_iff hs h.1 h.2.1 _ _ _ _)

theorem hit_probability (S : Scene) (ho : MeasurableSet Ω) (hc : MeasurableSet C) (t) :
    hitProb S Ω C t = (law Ω).real {ω | struck S C (raw ω ∩ active t)} := by
  have hd : MeasurableSet (space Ω) := ho.preimage measurable_fst
  have hm : MeasurableSet {ω | struck S C (raw ω ∩ active t)} := by
    simpa only [raw_cut,preimage_ofPred_eq] using
      (struck_meas S hc).preimage (cut_meas (active_meas t))
  rw [hitProb,measureReal_def,measureReal_def,← spatial_law ho,
    ← (cut_law_raw base hd).measure_preimage hm.nullMeasurableSet]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [causal S MeasurableSet.univ] with ω hw
  simp only [mem_preimage,mem_ofPred_eq,raw_cut,hitEvent]
  exact propext (hit_on_cut hw _ _ _)

end RsaFormal.ForceFront.Positive
