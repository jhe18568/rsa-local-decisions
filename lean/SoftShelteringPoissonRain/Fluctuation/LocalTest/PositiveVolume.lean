import SoftShelteringPoissonRain.Fluctuation.LocalTest.Pigeonhole

/-! # A late mark forces positive opportunity, uniformly over all choices in the past -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Test

variable {S : Scene} {D B : Set Pose} {X Y : Sky} {t : ℝ}

def clean (S : Scene) (D : Set Pose) (t : ℝ) (X : Sky) :=
  ¬contains (fun Y => Y ⊆ earlier t ∧ poseMeasure (Positive.residual S D Y) = 0 ∧
    ∃ p ∈ X, t ≤ p.2 ∧ p.1 ∈ Positive.residual S D Y) X

theorem clean_meas (S : Scene) (hd : MeasurableSet D) (t : ℝ) :
    MeasurableSet {ω | clean S D t (raw ω)} := by
  apply Measurable.setOf
  refine Measurable.not (selections measurable_id (A := fun ω Y =>
    Y ⊆ earlier t ∧ poseMeasure (Positive.residual S D Y) = 0 ∧
      ∃ p ∈ raw ω, t ≤ p.2 ∧ p.1 ∈ Positive.residual S D Y) ?_)
  intro n
  have hr : Measurable fun z : (Sample × RowT n) × Pose =>
      z.2 ∈ Positive.residual S D (range z.1.2) := residual_joint S hd measurable_snd
  simp only [range_subset_iff]
  exact (Measurable.forall fun i => ((earlier_meas t).mem.comp
    ((measurable_pi_apply i).comp measurable_snd))).and
    ((measurableSet_eq_fun (measurable_measure_prodMk_left (ν := poseMeasure) hr.setOf)
      measurable_const).mem.and (search measurable_fst
      (P := fun (z : Sample × RowT n) p => t ≤ p.2 ∧ p.1 ∈ Positive.residual S D (range z.2))
      ((measurableSet_le measurable_const measurable_snd.snd).mem.and
        (hr.comp (measurable_fst.prodMk measurable_snd.fst)))))

/-- Only a deterministic cut is used here. The old sample has countably
many finite subtables, so the selection itself need not be predictable. -/
theorem clean_ae (S : Scene) (hd : MeasurableSet D) (t : ℝ) :
    ∀ᵐ ω ∂storm, clean S D t (raw ω) := by
  refine split_ae t (clean_meas S hd t) ?_
  filter_upwards [old_support univ t] with x hx
  have h : ∀ᵐ y ∂fresh univ t, ∀ Y ∈ {Y | Y.Finite ∧ Y ⊆ raw x},
      poseMeasure (Positive.residual S D Y) = 0 → ∀ p ∈ raw y, p.1 ∉ Positive.residual S D Y := by
    rw [ae_ball_iff (countable_ofPred_finite_subset (raw_countable x))]
    intro Y hy
    by_cases he : poseMeasure (Positive.residual S D Y) = 0
    · exact (fresh_null univ t (residual_meas _ hd hy.1.countable) he).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (he h).elim
  filter_upwards [h,fresh_support univ t] with y h hy
  rintro ⟨Y,hs,hf,he,hz,p,hp,ht,hr⟩
  have hs' : Y ⊆ raw x := by
    rw [← (show Ordered t (raw x) (raw y) from ⟨hx,hy⟩).past_eq]
    exact subset_inter hs he
  exact h Y ⟨hf,hs'⟩ hz p (hp.resolve_left fun h => ht.not_gt (hx h)) hr

theorem clean.positive (h : clean S D t X) (hf : Y.Finite) (hy : Y ⊆ X) (he : Y ⊆ earlier t)
    {p : Atom} (hp : p ∈ X) (ht : t ≤ p.2) (hr : p.1 ∈ Positive.residual S D Y) :
    0 < poseMeasure (Positive.residual S D Y) :=
  pos_iff_ne_zero.mpr fun hz => h ⟨Y,hy,hf,he,hz,p,hp,ht,hr⟩

end Test

end RsaFormal.ForceFront.Fluctuation
