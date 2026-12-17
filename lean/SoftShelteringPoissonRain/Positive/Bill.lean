import SoftShelteringPoissonRain.Positive.Columns

/-! # From a first-seal spacetime volume to nonnegative linear rates -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Clocks
variable {m : ℕ} {A B : Vec m → Sky} {u : Vec m}

def payable (A : Vec m → Sky) := poseMeasure (restSet A) = 0 ∧
    ∀ i, poseMeasure (column A i) ≠ ⊤

def coefficients (A : Vec m → Sky) : Vec m := fun i => poseMeasure.real (column A i)

theorem coef_nn (A : Vec m → Sky) (i) : 0 ≤ coefficients A i := measureReal_nonneg

theorem coef_le (h : A 1 ⊆ B 1) (hb : payable B) (i) : coefficients A i ≤ coefficients B i :=
  measureReal_mono (fun _ hp => h hp) (hb.2 i)

theorem Stable.volume (hs : Stable A) (hm : MeasurableSet (A 1)) (hu : positive u) :
    base (A u) = poseMeasure (restSet A) * ⊤ +
      ∑ i, poseMeasure (column A i) * ENNReal.ofReal (u i) := by
  let D := restSet A ×ˢ Ici (finish u)
  let E := fun i => column A i ×ˢ strip u i
  have he : A u =ᵐ[base] D ∪ ⋃ i, E i := by
    filter_upwards [ae_restrict_mem (μ := ambient)
      (MeasurableSet.univ.prod (measurableSet_Ioi (a := (0:ℝ))) :
        MeasurableSet ((univ : Set Pose) ×ˢ Ioi (0:ℝ)))] with p hp
    apply propext
    constructor
    · intro h
      rcases in_some_strip hu (show 0 < p.2 from hp.2).le with ht|⟨i,ht⟩
      · exact .inl ⟨(hs.after hu _ ht).mp h,ht⟩
      · exact .inr (mem_iUnion.mpr ⟨i,(hs.at_strip hu _ ht).mp h,ht⟩)
    · rintro (h|h)
      · exact (hs.after hu _ h.2).mpr h.1
      · obtain ⟨i,hi⟩ := mem_iUnion.mp h
        exact (hs.at_strip hu _ hi.2).mpr hi.1
  have hi : Pairwise (Function.onFun Disjoint E) := by
    intro i j h
    exact Set.disjoint_left.mpr fun _ ha hb =>
      Set.disjoint_left.mp (strip_disjoint hu h) ha.2 hb.2
  have hd : Disjoint D (⋃ i, E i) := Set.disjoint_iUnion_right.mpr fun i =>
    Set.disjoint_left.mpr fun p hp h => h.2.2.not_ge ((clock_ends hu i).trans hp.2)
  have hme (i) : MeasurableSet (E i) := (column_meas hm i).prod measurableSet_Ico
  rw [measure_congr he,measure_union hd (MeasurableSet.iUnion hme),measure_iUnion hi hme,tsum_fintype]
  simp only [split_base,D,E,Measure.prod_prod,time_after hu,time_strip hu]

theorem Stable.decay_formula (hs : Stable A) (hm : MeasurableSet (A 1)) (hu : positive u) :
    decay (base (A u)) =
      if payable A then ENNReal.ofReal (Real.exp (-(cost (coefficients A) u))) else 0 := by
  rw [hs.volume hm hu]
  by_cases hb : payable A
  · rw [ite_eq_left hb,hb.1,zero_mul,zero_add]
    have hf (i) (_hi : i ∈ (Finset.univ : Finset (Fin m))) :=
      ENNReal.mul_ne_top (hb.2 i) (ENNReal.ofReal_ne_top (r := u i))
    rw [decay_finite (ENNReal.sum_lt_top.mpr fun i h => (hf i h).lt_top).ne,
      ENNReal.toReal_sum hf]
    simp only [cost,coefficients,measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal (hu _).le]
  · rw [ite_eq_right hb]
    unfold payable at hb
    push Not at hb
    by_cases h : poseMeasure (restSet A) = 0
    · obtain ⟨i,hi⟩ := hb h
      have ht := Finset.single_le_sum (f := fun j => poseMeasure (column A j) * ENNReal.ofReal (u j))
        (fun _ _ => bot_le) (Finset.mem_univ i)
      rw [hi,ENNReal.top_mul (ENNReal.ofReal_pos.mpr (hu i)).ne'] at ht
      rw [top_unique ht,add_top,decay_top]
    · rw [ENNReal.mul_top h,top_add,decay_top]

end Clocks

end RsaFormal.ForceFront.Positive
