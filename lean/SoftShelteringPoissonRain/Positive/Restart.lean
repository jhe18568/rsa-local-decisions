import SoftShelteringPoissonRain.Positive.ClockShift

/-! # The terminal conditional probability tests every measurable prefix event -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

variable {S : Scene} {Ω C : Set Pose} {X Y : Sky} {t : ℝ}

def reached (C Y : Set Pose) := ∃ p ∈ Y, p ∈ C

def fullChance (S : Scene) (Ω C Y : Set Pose) :=
  if reached C Y then 1 else opportunity S Ω C Y

def conditional (S : Scene) (Ω C : Set Pose) (ω : Sample) :=
  fullChance S Ω C (positions S (raw ω))

theorem reached_iff (S : Scene) (C X) : reached C (positions S X) ↔ struck S C X :=
  ⟨by rintro ⟨_,⟨p,hp,rfl⟩,hc⟩; exact ⟨p,hp,hc⟩,
    fun ⟨p,hp,hc⟩ => ⟨_,⟨p,hp,rfl⟩,hc⟩⟩

theorem op_bounds (S : Scene) (Ω C Y) :
    opportunity S Ω C Y ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg,measureReal_le_one⟩

theorem conditional_bounds (S : Scene) (Ω C ω) :
    conditional S Ω C ω ∈ Icc (0:ℝ) 1 := by
  unfold conditional fullChance
  split
  · exact ⟨zero_le_one,le_rfl⟩
  · exact op_bounds _ _ _ _

theorem op_meas (S : Scene) (ho : MeasurableSet Ω) (hc : MeasurableSet C) :
    Measurable (fun ω => opportunity S Ω C (positions S (raw ω))) := by
  have he := (struck_meas S hc).preimage (replay_meas S)
  simp only [preimage_ofPred_eq,raw_cut] at he
  simp_rw [← renewed S ho hc (t := 0) le_rfl]
  exact (measurable_measure_prodMk_left (ν := fresh Ω 0) he).ennreal_toReal

theorem conditional_meas (S : Scene) (ho : MeasurableSet Ω) (hc : MeasurableSet C) :
    Measurable (conditional S Ω C) := by
  have hm : MeasurableSet {ω | reached C (positions S (raw ω))} := by
    simp only [reached_iff]; exact struck_meas S hc
  exact Measurable.ite hm measurable_const (op_meas S ho hc)

theorem conditional_int (S : Scene) (ho : MeasurableSet Ω) (hc : MeasurableSet C) (t) :
    Integrable (conditional S Ω C) (old Ω t) :=
  bounded_integrable (conditional_meas _ ho hc) (conditional_bounds _ _ _)

def rehit (S : Scene) (C : Set Pose) (x y : Sample) :=
  struck S C (raw x) ∨ struck S C (raw y ∩ legalFuture S (positions S (raw x)))

theorem rehit_meas (S : Scene) (hc : MeasurableSet C) :
    MeasurableSet {z : Sample × Sample | rehit S C z.1 z.2} := by
  have he := (struck_meas S hc).preimage (replay_meas S)
  simp only [preimage_ofPred_eq,raw_cut] at he
  exact ((struck_meas S hc).preimage measurable_fst).union he

theorem rehit_eq (S : Scene) (ho : MeasurableSet Ω) (hc : MeasurableSet C)
    (ht : 0 ≤ t) (x) : (fresh Ω t).real {y | rehit S C x y} = conditional S Ω C x := by
  rw [conditional,fullChance,reached_iff,← renewed S ho hc ht]
  by_cases h : struck S C (raw x) <;> simp [rehit,h]

/-- The hit check precedes every residual classification. This identity
also applies to histories with two or more compatible target winners. -/
theorem restart_law (S : Scene) (ho : MeasurableSet Ω) (hc : MeasurableSet C)
    (ht : 0 ≤ t) {A : Set Sample} (ha : MeasurableSet A) :
    (law Ω).real {ω | cut (earlier t) ω ∈ A ∧ struck S C (raw ω)} =
      ∫ x in A, conditional S Ω C x ∂old Ω t := by
  let B := {z : Sample × Sample | z.1 ∈ A ∧ rehit S C z.1 z.2}
  have hb : MeasurableSet B := (ha.preimage measurable_fst).inter (rehit_meas S hc)
  have he : {ω | cut (earlier t) ω ∈ A ∧ struck S C (raw ω)} =ᵐ[law Ω]
      separate (earlier t) ⁻¹' B := by
    filter_upwards [causal S ho] with ω hw
    let x := cut (earlier t) ω
    let y := cut (earlier t)ᶜ ω
    have hu : raw x ∪ raw y = raw ω := (raw_paste x y).symm.trans (paste_separate _ _)
    have h₁ : Ordered t (raw x) (raw y) :=
      ⟨(raw_cut _ _).subset.trans inter_subset_right,(raw_cut _ _).subset.trans inter_subset_right⟩
    have h := restart_hit C h₁ (hu.symm ▸ hw)
    rw [hu] at h
    exact propext (and_congr_right fun _ => h)
  have hi (x : Sample) : (fresh Ω t).real (Prod.mk x ⁻¹' B) =
      A.indicator (conditional S Ω C) x := by
    rw [indicator,← rehit_eq S ho hc ht]
    by_cases hx : x ∈ A <;> simp [B,hx,preimage]
  rw [measureReal_congr he,measureReal_def,
    (separate_law _ (earlier_meas t)).measure_preimage hb.nullMeasurableSet,
    Measure.prod_apply hb,← integral_toReal (measurable_measure_prodMk_left hb).aemeasurable
      (Eventually.of_forall fun _ => measure_lt_top _ _),← integral_indicator ha]
  exact integral_congr_ae (Eventually.of_forall hi)

theorem terminal_eq (S : Scene) (ho : MeasurableSet Ω) (hc : MeasurableSet C) (ht : 0 ≤ t) :
    hitProb S Ω C ⊤ = ∫ x, conditional S Ω C x ∂old Ω t := by
  rw [hit_probability S ho hc,active_all]
  simpa only [mem_univ,true_and,Measure.restrict_univ,inter_univ] using
    restart_law S ho hc ht MeasurableSet.univ

theorem current_eq (S : Scene) (ho : MeasurableSet Ω) (hc : MeasurableSet C) (ht : 0 < t) :
    hitProb S Ω C (ENNReal.ofReal t) = (old Ω t).real {x | struck S C (raw x)} := by
  rw [hit_probability S ho hc,active_finite ht,measureReal_def,measureReal_def,
    ← (cut_law_raw (intensity Ω) (earlier_meas _)).measure_preimage (struck_meas S hc).nullMeasurableSet]
  simp only [preimage_ofPred_eq,raw_cut,law]

end RsaFormal.ForceFront.Positive
