import SoftShelteringPoissonRain.Pocket.Outcome

/-! # The observed past, with arrivals at the indicated time included -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {z : Point} {s t : ℝ} {X : Sky}

/-- All ambient measurable events determined by a record. In particular
a set of marks carries neither the shell labels nor the array orders. -/
abbrev information {α : Type} (f : Sample → α) :=
  MeasurableSpace.comap f (MeasurableSpace.map f inferInstance)

theorem information_le {α : Type} (f : Sample → α) :
    information f ≤ (inferInstance : MeasurableSpace Sample) := by
  rintro _ ⟨_,h,rfl⟩
  exact h

theorem forget_info {α β : Type} (f : Sample → α) (g : α → β) :
    information (g ∘ f) ≤ information f := by
  rintro _ ⟨B,h,rfl⟩
  exact ⟨g ⁻¹' B,h,rfl⟩

def byTime (t : ℝ) : Sky := {q | q.2 ≤ t}

theorem byTime_meas (t) : MeasurableSet (byTime t) :=
  measurableSet_le measurable_snd measurable_const

def arrivals (t : ℝ) := cut (byTime t)

theorem arrivals_joint : Measurable (fun x : ℝ × Sample => arrivals x.1 x.2) := by
  have hm := keep_joint (D := byTime)
    (measurableSet_le measurable_snd.snd measurable_fst)
  exact Measurable.of_eval fun k =>
    hm.comp (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))

abbrev rainHistory (t : ℝ) := information (fun ω => raw (arrivals t ω))

abbrev winningHistory (z : Point) (t : ℝ) :=
  information (fun ω => winnersAt (arena z) (raw (arrivals t ω)))

abbrev poseInfo (z : Point) (t : ℝ) :=
  information (fun ω => positions (arena z) (raw (arrivals t ω)))

theorem information_order (z : Point) (t : ℝ) :
    poseInfo z t ≤ winningHistory z t ∧ winningHistory z t ≤ rainHistory t ∧
    rainHistory t ≤ (inferInstance : MeasurableSpace Sample) :=
  ⟨forget_info _ (fun X : Sky => Prod.fst '' X),forget_info _ (winnersAt (arena z)),
    information_le _⟩

theorem rainHistory_mono : Monotone rainHistory := by
  intro s t h
  have hs : byTime s ⊆ byTime t := fun p hp => (show p.2 ≤ s from hp).trans h
  have he : (fun ω => raw (arrivals s ω)) =
      (fun X : Sky => X ∩ byTime s) ∘ (fun ω => raw (arrivals t ω)) := by
    ext ω
    simp only [Function.comp_apply,arrivals,raw_cut,inter_assoc,inter_eq_self_of_subset_right hs]
  rw [rainHistory,he]
  exact forget_info _ _

theorem history_test {B : Set Sample} (ht : MeasurableSet[rainHistory t] B) :
    B =ᵐ[law plane] cut (earlier t) ⁻¹' B := by
  obtain ⟨A,_,rfl⟩ := ht
  filter_upwards [Saturation.cutoff plane t] with ω hw
  have he : raw (arrivals t ω) = raw (arrivals t (cut (earlier t) ω)) := by
    have hs : earlier t ⊆ byTime t := fun p hp => (show p.2 < t from hp).le
    rw [arrivals,raw_cut,raw_cut,raw_cut,inter_assoc,inter_eq_self_of_subset_left hs]
    exact hw.symm
  exact congrArg (· ∈ A) he

theorem winners_inclusive {S : Scene} (h : Causal S X) (t : ℝ) :
    winnersAt S (X ∩ byTime t) = winnersAt S X ∩ byTime t := by
  have he : ∀ p ∈ X ∩ byTime t, chosen S X p ↔ chosen S (X ∩ byTime t) p := by
    apply unique_decisions (h.sub inter_subset_left)
    intro p hp
    rw [decision h hp.1]
    exact ⟨fun e q hq => e q hq.1,fun e q hq hpq =>
      e q ⟨hq,hpq.1.le.trans hp.2⟩ hpq⟩
  exact Set.ext fun p =>
    ⟨fun ⟨hp,h₁⟩ => ⟨⟨hp.1,(he _ hp).mpr h₁⟩,hp.2⟩,
      fun ⟨hp,h₁⟩ => ⟨⟨hp.1,h₁⟩,(he _ ⟨hp.1,h₁⟩).mp hp.2⟩⟩

theorem seen_inclusive (h : RegularRain (arena z) plane X) (t : ℝ) :
    seen (arena z) (X ∩ byTime t) = through z t X := by
  ext p
  rw [seen_mem (h.sub inter_subset_left),through_mem h,winners_inclusive h.1]
  exact and_congr_right fun _ => exists_congr fun _ => and_comm

end RsaFormal.ForceFront.Pocket
