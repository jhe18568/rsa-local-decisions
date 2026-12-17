import SoftShelteringPoissonRain.Fluctuation.LocalTest.LateMark

/-! # Translation invariance of the existential local test on original rain -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

theorem shift_base (z : Point) : MeasurePreserving (shift z) base base := by
  rw [split_base]
  exact (translate_preserves z).prod (MeasurePreserving.id times)

namespace Test

variable {S : Scene} {D B D' B' : Set Pose} {t : ℝ} {z : Point} {X : Sky}

theorem transfer (hd : MeasurableSet D')
    (hB : ∀ x, translate z x ∈ B' ↔ x ∈ B)
    (hD : ∀ x, translate z x ∈ D' ↔ x ∈ D)
    (h : bad S B D t X) : bad S B' D' t (shift z '' X) := by
  obtain ⟨Y,hy,hf,hb,hc,he,hv⟩ := h
  refine ⟨_,image_mono hy,hf.image (shift z),?_,?_,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨(hB _).mpr (hb hp).1,(hb hp).2⟩
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ hn h
    exact hc p hp q hq (fun e => hn (e ▸ rfl)) ((shift_hit (S := S) rfl z _ _).mp h)
  · rintro _ ⟨p,hp,rfl⟩ ha
    obtain ⟨q,hq,ht,hi⟩ := he _ hp ⟨(hD _).mp ha.1,ha.2⟩
    exact ⟨_,⟨q,hq,rfl⟩,ht,(shift_hit rfl z _ _).mpr hi⟩
  · rw [← (translate_preserves z).measure_preimage
      (residual_meas S hd (hf.image _).countable).nullMeasurableSet]
    refine hv.trans_le (measure_mono ?_)
    rintro p ⟨hp,hi⟩
    refine ⟨(hD _).mpr hp,?_⟩
    rintro _ ⟨q,hq,rfl⟩ hh
    exact hi q hq ((shift_hit rfl z _ _).mp hh)

theorem relocate (S : Scene) (hb : MeasurableSet B') (hd : MeasurableSet D')
    (hB : ∀ x, translate z x ∈ B' ↔ x ∈ B)
    (hD : ∀ x, translate z x ∈ D' ↔ x ∈ D) (t) :
    chance S B D t ≤ chance S B' D' t := by
  rw [chance,chance,← transport (P := bad S B' D' t) (shift_base z) (bad_meas S hb hd t)]
  exact measure_mono fun _ h => transfer hd hB hD h

end Test

end RsaFormal.ForceFront.Fluctuation
