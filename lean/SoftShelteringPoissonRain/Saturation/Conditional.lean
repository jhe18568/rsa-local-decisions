import SoftShelteringPoissonRain.Saturation.Restart

/-! # Future hits conditional on the whole prefix and on its accepted positions -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

namespace Zone
variable {S : Scene} (Z : Zone S) {Y U : State} {n : ℕ}

variable {Ω : Set Pose} {X Y : Sky} {t : ℝ}

/-- A new success after the deterministic cut. The initial condition can
be an infinite set of already accepted positions. -/
def next (U : Set Pose) := {y : Sample | struck S Z.C (raw y ∩ legalFuture S U)}

def chance (Ω : Set Pose) (t : ℝ) (U : Set Pose) := (fresh Ω t).real (Z.next U)

def laterHit (t : ℝ) (X : Sky) := ∃ q ∈ winnersAt S X, t ≤ q.2 ∧ q.1 ∈ Z.C

theorem next_joint : MeasurableSet {z : Sample × Sample | z.2 ∈ Z.next (positions S (raw z.1))} := by
  have h := (struck_meas S Z.meas).preimage (replay_meas S)
  simpa only [next,mem_ofPred_eq,preimage_ofPred_eq,raw_cut] using h

theorem next_meas (U : Set Pose) : MeasurableSet (Z.next U) := by
  have h := (struck_meas S Z.meas).preimage
    (cut_meas (legalFuture_closed S U).measurableSet)
  simpa only [next,preimage_ofPred_eq,raw_cut] using h

theorem chance_meas (Ω : Set Pose) (t : ℝ) :
    Measurable (fun x => Z.chance Ω t (positions S (raw x))) :=
  (measurable_measure_prodMk_left (ν := fresh Ω t) Z.next_joint).ennreal_toReal

theorem chance_bounds (Ω : Set Pose) (t : ℝ) (U : Set Pose) :
    Z.chance Ω t U ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg,measureReal_le_one⟩

theorem later_meas (t : ℝ) : Measurable (fun ω => Z.laterHit t (raw ω)) := by
  have he (ω) : Z.laterHit t (raw ω) ↔ ∃ p ∈ raw ω,
      chosen S (raw ω) p ∧ t ≤ p.2 ∧ p.1 ∈ Z.C := by
    simp [laterHit,winnersAt,and_assoc]
  simp_rw [he]
  exact search measurable_id ((chosen_meas S).and
    ((measurableSet_le measurable_const measurable_snd.snd).mem.and
      (Z.meas.mem.comp measurable_snd.fst)))

theorem next_iff {y : Sample} (ho : Ordered t X (raw y)) (h : Causal S (X ∪ raw y)) :
    y ∈ Z.next (positions S X) ↔ Z.laterHit t (X ∪ raw y) := by
  rw [laterHit,restart ho h]
  constructor
  · rintro ⟨p,hp,hc⟩
    exact ⟨p,.inr hp,le_of_not_gt (ho.2 hp.1.1),hc⟩
  · rintro ⟨p,hp|hp,ht,hc⟩
    · exact (ht.not_gt (ho.1 hp.1)).elim
    · exact ⟨p,hp,hc⟩

theorem future_iff (t : ℝ) (h : Causal S X) :
    struck S Z.C X ↔ struck S Z.C (past t X) ∨ Z.laterHit t X := by
  unfold struck laterHit
  rw [winners_past h]
  constructor
  · rintro ⟨p,hp,hc⟩
    exact (lt_or_ge p.2 t).elim (fun ht => .inl ⟨p,⟨hp,ht⟩,hc⟩)
      (fun ht => .inr ⟨p,hp,ht,hc⟩)
  · rintro (⟨p,hp,hc⟩|⟨p,hp,_,hc⟩)
    · exact ⟨p,hp.1,hc⟩
    · exact ⟨p,hp,hc⟩

/-- This identity tests the proposed conditional probability against
*every* measurable prefix event. The right side reads the past only
through the accepted pose configuration. -/
theorem conditional (hΩ : MeasurableSet Ω) (t : ℝ) {A : Set Sample} (ha : MeasurableSet A) :
    (law Ω).real {ω | cut (earlier t) ω ∈ A ∧ Z.laterHit t (raw ω)} =
      ∫ x in A, Z.chance Ω t (positions S (raw x)) ∂old Ω t := by
  let B := {z : Sample × Sample | z.1 ∈ A ∧ z.2 ∈ Z.next (positions S (raw z.1))}
  have hb : MeasurableSet B := (ha.preimage measurable_fst).inter Z.next_joint
  have he : {ω | cut (earlier t) ω ∈ A ∧ Z.laterHit t (raw ω)} =ᵐ[law Ω]
      separate (earlier t) ⁻¹' B := by
    filter_upwards [causal S hΩ] with ω hw
    let x := cut (earlier t) ω
    let y := cut (earlier t)ᶜ ω
    have hu : raw x ∪ raw y = raw ω := (raw_paste x y).symm.trans (paste_separate _ _)
    have ho : Ordered t (raw x) (raw y) :=
      ⟨(raw_cut _ _).subset.trans inter_subset_right,(raw_cut _ _).subset.trans inter_subset_right⟩
    have hn := Z.next_iff ho (hu.symm ▸ hw)
    rw [hu] at hn
    exact propext (and_congr_right fun _ => hn.symm)
  have hi (x : Sample) : (fresh Ω t).real (Prod.mk x ⁻¹' B) =
      A.indicator (fun x => Z.chance Ω t (positions S (raw x))) x := by
    by_cases hx : x ∈ A <;> simp [B,hx,indicator,preimage,chance]
  rw [measureReal_congr he,measureReal_def,
    (separate_law _ (earlier_meas t)).measure_preimage hb.nullMeasurableSet,
    Measure.prod_apply hb,← integral_toReal
      (measurable_measure_prodMk_left hb).aemeasurable
        (Filter.Eventually.of_forall fun _ => measure_lt_top _ _),← integral_indicator ha]
  exact integral_congr_ae (Filter.Eventually.of_forall hi)

end Zone
end RsaFormal.ForceFront.Saturation
