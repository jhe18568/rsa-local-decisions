import SoftShelteringPoissonRain.Fluctuation.Windows.Cancel

/-! # Partial nonnegative lower integrals for each individual label -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

theorem finite_mass {α ι : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (f : ι → Set α) (hm : ∀ i, MeasurableSet (f i))
    (hu : ∀ᵐ ω ∂μ, ∀ i j, ω ∈ f i → ω ∈ f j → i = j)
    (I : Finset ι) {D : Set α} (hd : ∀ᵐ ω ∂μ, ∀ i ∈ I, ω ∈ f i → ω ∈ D) :
    ∑ i ∈ I, μ.real (f i) ≤ μ.real D := by
  have hp : (I : Set ι).Pairwise (Function.onFun (AEDisjoint μ) f) := by
    intro i _ j _ hn
    change μ (f i ∩ f j) = 0
    suffices ∀ᵐ ω ∂μ, ¬ ω ∈ f i ∩ f j by simpa using ae_iff.mp this
    filter_upwards [hu] with ω h h'
    exact hn (h _ _ h'.1 h'.2)
  rw [← measureReal_biUnion_finset₀ hp (fun _ _ => (hm _).nullMeasurableSet)]
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae _)
  filter_upwards [hd] with ω h h'
  obtain ⟨i,hi⟩ := mem_iUnion.mp h'
  obtain ⟨k,hk⟩ := mem_iUnion.mp hi
  exact h _ k hk

namespace Probe

variable {S : Scene} {a b : Probe S}

structure Lower (a : Probe S) where
  paid : Finset Label
  fee : Label → ℝ
  valid : ∀ i ∈ paid, fee i ∈ Icc 0 (a.weight i)

namespace Lower

variable (l : Lower a) (r : Lower b)

def total (s : Bool) := ∑ i ∈ l.paid.filter (fun i : Label => i.1 = s), l.fee i

def band : Estimate := ⟨l.total true,1-l.total false⟩

def pairs (s : Bool) := (l.paid ×ˢ r.paid).filter (fun i => i ∈ a.separated b s)

def credit (s : Bool) := ∑ i ∈ l.pairs r s, l.fee i.1 * r.fee i.2

theorem total_nonneg (s) : 0 ≤ l.total s :=
  Finset.sum_nonneg fun i hi => (l.valid i (Finset.mem_filter.mp hi).1).1

theorem total_le (s) : l.total s ≤ storm.real (if s then a.event else a.eventᶜ) := by
  unfold total
  refine le_trans (b := ∑ i ∈ l.paid.filter (fun i : Label => i.1 = s), a.weight i)
    (Finset.sum_le_sum fun i hi => (l.valid i (Finset.mem_filter.mp hi).1).2) ?_
  refine finite_mass a.bin a.bin_meas (a.complete.mono fun _ h => h.2.2) _ ?_
  filter_upwards [a.complete] with ω h i hi h'
  rw [← (Finset.mem_filter.mp hi).2]
  by_cases he : i.1 = true
  · rw [ite_eq_left he]; exact (h.2.1 i h').mp he
  · rw [ite_eq_right he]; exact mt (h.2.1 i h').mpr he

theorem range : l.band.valid (storm.real a.event) := by
  have h := l.total_le false
  rw [ite_eq_right Bool.false_ne_true,measureReal_compl a.meas,probReal_univ] at h
  exact ⟨l.total_nonneg _,⟨l.total_le true,show _ ≤ 1-l.total false by linarith⟩,
    sub_le_self _ (l.total_nonneg _)⟩

theorem credit_le (s) : l.credit r s ≤
    (storm.prod storm).real (group (a.copies b) (a.separated b s)) := by
  refine le_trans (b := ∑ i ∈ l.pairs r s, (storm.prod storm).real (a.copies b i))
    (Finset.sum_le_sum ?_) ?_
  · intro i hi
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hi).1
    rw [copies,measureReal_prod_prod]
    exact mul_le_mul (l.valid _ hi).2 (r.valid _ hj).2 (r.valid _ hj).1 measureReal_nonneg
  · apply finite_mass _ (a.copies_meas b) (a.copies_unique b)
    exact Eventually.of_forall fun _ i hi h =>
      mem_iUnion.mpr ⟨⟨i,(Finset.mem_filter.mp hi).2⟩,h⟩

end Lower
end Probe

end RsaFormal.ForceFront.Fluctuation
