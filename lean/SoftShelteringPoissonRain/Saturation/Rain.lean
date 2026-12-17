import SoftShelteringPoissonRain.Saturation.Split
import Mathlib.Probability.ProductMeasure

/-! # Locally finite unit rain, with arbitrary spatial and temporal restrictions -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

def shell (k : ℕ) : Sky := {q | ⌊‖q‖⌋₊ = k}

theorem shell_meas (k : ℕ) : MeasurableSet (shell k) := by
  simp only [shell,Nat.floor_eq_iff (norm_nonneg _)]
  exact (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)

theorem shell_bounded (k : ℕ) : Bornology.IsBounded (shell k) := by
  refine Metric.isBounded_ball.subset (show shell k ⊆ Metric.ball 0 ((k:ℝ)+1) from ?_)
  intro q h
  rw [Metric.mem_ball,dist_zero_right]
  exact ((Nat.floor_eq_iff (norm_nonneg q)).mp h).2

def raw (ω : Sample) : Sky := ⋃ k, pts (ω k)

def tag (a : Rain) : Sample := fun k => keep (shell k) a

def cut (D : Sky) (ω : Sample) : Sample := fun k => keep D (ω k)

def paste (x y : Sample) : Sample := fun k => append (x k) (y k)

theorem raw_tag (a : Rain) : raw (tag a) = pts a := by
  ext q
  simp only [raw,tag,mem_iUnion,pts_keep,mem_inter_iff]
  exact ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨⌊‖q‖⌋₊,h,rfl⟩⟩

theorem raw_cut (D : Sky) (ω : Sample) : raw (cut D ω) = raw ω ∩ D := by
  simp only [raw,cut,pts_keep,iUnion_inter]

theorem raw_paste (x y : Sample) : raw (paste x y) = raw x ∪ raw y := by
  ext q
  simp only [paste,raw,mem_iUnion,pts_append,mem_union,exists_or]

theorem tag_meas : Measurable tag := Measurable.of_eval fun k => keep_meas (shell_meas k)

theorem cut_meas {D : Sky} (hd : MeasurableSet D) : Measurable (cut D) :=
  Measurable.of_eval fun k => (keep_meas hd).comp (measurable_pi_apply k)

theorem paste_meas : Measurable (Function.uncurry paste) :=
  Measurable.of_eval fun k => append_meas.comp (f := fun z : Sample × Sample => (z.1 k,z.2 k))
    (((measurable_pi_apply k).comp
    measurable_fst).prodMk ((measurable_pi_apply k).comp measurable_snd))

def part (μ : Measure Atom) (k : ℕ) := μ.restrict (shell k)

instance part_finite (μ : Measure Atom) [IsFiniteMeasureOnCompacts μ] (k : ℕ) :
    IsFiniteMeasure (part μ k) :=
  isFiniteMeasure_restrict.mpr (shell_bounded k).measure_lt_top.ne

/-- Independent labelled Poisson clouds on disjoint norm shells. The
spacetime outside the observation window is allowed infinite intensity. -/
def spray (μ : Measure Atom) [IsFiniteMeasureOnCompacts μ] : Measure Sample :=
  Measure.infinitePi fun k => process (part μ k)

instance spray_probability (μ : Measure Atom) [IsFiniteMeasureOnCompacts μ] :
    IsProbabilityMeasure (spray μ) := by unfold spray; infer_instance

theorem spray_eval (μ : Measure Atom) [IsFiniteMeasureOnCompacts μ] (k : ℕ) :
    MeasurePreserving (Function.eval k) (spray μ) (process (part μ k)) :=
  measurePreserving_eval_infinitePi _ _

def Aligned (ω : Sample) := ∀ k, pts (ω k) ⊆ shell k

theorem tag_aligned (a : Rain) : Aligned (tag a) :=
  fun k => (pts_keep (shell k) a).subset.trans inter_subset_right

theorem Aligned.cut_closed {ω : Sample} (h : Aligned ω) (D : Sky) : Aligned (cut D ω) :=
  fun k => (pts_keep D (ω k)).subset.trans (inter_subset_left.trans (h k))

theorem Aligned.paste_closed {x y : Sample} (hx : Aligned x) (hy : Aligned y) :
    Aligned (paste x y) :=
  fun k => (pts_append (x k) (y k)).subset.trans (union_subset (hx k) (hy k))

theorem aligned (μ : Measure Atom) [IsFiniteMeasureOnCompacts μ] :
    ∀ᵐ ω ∂spray μ, Aligned ω := by
  refine ae_all_iff.mpr fun k => (spray_eval μ k).quasiMeasurePreserving.ae (p := fun a => pts a ⊆ shell k) ?_
  filter_upwards [process_inside (part μ k) (shell_meas k)
    (ae_restrict_mem (shell_meas k))] with a h
  rintro q ⟨i,rfl⟩
  exact h i

theorem supported {μ : Measure Atom} [IsFiniteMeasureOnCompacts μ] {D : Sky}
    (hd : MeasurableSet D) (hs : ∀ᵐ q ∂μ, q ∈ D) : ∀ᵐ ω ∂spray μ, raw ω ⊆ D := by
  have he (k) : ∀ᵐ ω ∂spray μ, pts (ω k) ⊆ D := by
    refine (spray_eval μ k).quasiMeasurePreserving.ae (p := fun a => pts a ⊆ D) ?_
    filter_upwards [process_inside (part μ k) hd (ae_restrict_of_ae hs)] with a h
    rintro q ⟨i,rfl⟩
    exact h i
  filter_upwards [ae_all_iff.mpr he] with ω h
  exact iUnion_subset h

end RsaFormal.ForceFront.Saturation
