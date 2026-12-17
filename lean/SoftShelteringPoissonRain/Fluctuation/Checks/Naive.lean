import SoftShelteringPoissonRain.Fluctuation.Checks.Adaptive

/-! # The forced ordinary nine-cell process is only one allowable selection -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Test

def ordinary (S : Scene) (B D : Set Pose) (t : ℝ) (X : Sky) :=
  0 < poseMeasure (Positive.residual S D (winnersAt S (X ∩ (B ×ˢ Ioo 0 t))))

variable {S : Scene} {B D : Set Pose} {t : ℝ} {ω : Sample}

theorem ordinary_meas (S : Scene) (hb : MeasurableSet B) (hd : MeasurableSet D) (t) :
    MeasurableSet {ω | ordinary S B D t (raw ω)} := by
  have hm : MeasurableSet {z : Sample × Pose |
      z.2 ∈ Positive.residual S D (winnersAt S (raw z.1))} := by
    have he (z : Sample × Pose) : z.2 ∈ Positive.residual S D (winnersAt S (raw z.1)) ↔
        z.2 ∈ D ∧ ∀ p ∈ raw z.1, chosen S (raw z.1) p → ¬S.collide z.2 p.1 :=
      ⟨fun h => ⟨h.1,fun p hp hc => h.2 p ⟨hp,hc⟩⟩,fun h =>
        ⟨h.1,fun p hp => h.2 p hp.1 hp.2⟩⟩
    simp only [he]
    exact ((hd.mem.comp measurable_snd).and (all_marks measurable_fst
      (P := fun (z : Sample × Pose) p => chosen S (raw z.1) p → ¬S.collide z.2 p.1)
      (((chosen_meas _).comp (measurable_fst.fst.prodMk measurable_snd)).imp
        (hit_comp S measurable_fst.snd measurable_snd.fst).mem.not))).setOf
  have hh : MeasurableSet {ω | 0 < poseMeasure (Positive.residual S D (winnersAt S (raw ω)))} :=
    measurableSet_lt measurable_const (measurable_measure_prodMk_left hm)
  simpa only [preimage_ofPred_eq,raw_cut,ordinary] using
    hh.preimage (cut_meas (hb.prod (measurableSet_Ioo (a := 0) (b := t))))

theorem ordinary_bad (hb : Bornology.IsBounded B) (hd : D ⊆ B) (ha : Aligned ω)
    (hr : RegularRain S univ (raw ω)) (h : ordinary S B D t (raw ω)) :
    bad S B D t (raw ω) := by
  let X := raw ω ∩ (B ×ˢ Ioo 0 t)
  let Y := winnersAt S X
  have hx : X.Finite := ha.locally_finite (hb.prod
    (isCompact_Icc.isBounded.subset Ioo_subset_Icc_self))
  have hy := hr.sub (Y := X) inter_subset_left
  refine ⟨Y,fun _ h => h.1.1,hx.subset (fun _ h => h.1),fun _ h => h.1.2,
    fun _ hp _ hq => winners_compatible hy.1 hy.2.1 hp hq,?_,h⟩
  intro p hp hc
  have he : p ∈ X := ⟨hp,hd hc.1,hc.2⟩
  by_cases hm : chosen S X p
  · exact ⟨p,⟨he,hm⟩,le_rfl,self_hit _ _⟩
  rw [decision hy.1 he] at hm
  push Not at hm
  obtain ⟨q,hq,hh,hq'⟩ := hm
  exact ⟨q,⟨hq,hq'⟩,hh.1.le,hh.2⟩

end Test

end RsaFormal.ForceFront.Fluctuation
