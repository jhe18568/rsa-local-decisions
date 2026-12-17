import SoftShelteringPoissonRain.DiskDecision.PairPrices
import SoftShelteringPoissonRain.DiskDecision.Competing

/-! # Summing the distance-weighted shells over all ordered centers -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {z : Point} {s v h δ : ℝ} {g : Point × Point → ℝ≥0∞}

def shellAt (δ : ℝ) (j : ℕ) := Ioc (dyad δ j / 4) (dyad δ j)

theorem split_pairs (z s v h δ X) (g : Point × Point → ℝ≥0∞) :
    (∑' a : ↥(pairsAt z s v h univ X), g a.val) ≤
      (∑' a : ↥(pairsAt z s v h (Ici δ) X), g a.val) +
      ∑' j, ∑' a : ↥(pairsAt z s v h (shellAt δ j) X), g a.val := by
  simp_rw [tsum_subtype]
  rw [ENNReal.tsum_comm (f := fun j => (pairsAt z s v h (shellAt δ j) X).indicator g),
    ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro p
  by_cases hp : p ∈ pairsAt z s v h univ X
  · rw [indicator_of_mem hp]
    obtain ⟨hp₁,hp₂,hn,_⟩ := pairsAt_iff.mp hp
    rcases le_total δ (gapSize p) with hd|hd
    · have hf : p ∈ pairsAt z s v h (Ici δ) X := pairsAt_iff.mpr ⟨hp₁,hp₂,hn,hd⟩
      exact (indicator_of_mem hf _).symm.le.trans le_self_add
    · have h₀ : 0 < gapSize p := (euclid_nn _ _).lt_of_ne (Ne.symm (mt zero_iff.mp hn))
      obtain ⟨j,hj⟩ := separation_bin h₀ hd
      have hc : p ∈ pairsAt z s v h (shellAt δ j) X := pairsAt_iff.mpr ⟨hp₁,hp₂,hn,hj⟩
      exact le_add_left (le_trans (indicator_of_mem hc g).symm.le
        (ENNReal.le_tsum (f := fun i => (pairsAt z s v h (shellAt δ i) X).indicator g p) j))
  · rw [indicator_of_notMem hp]; exact bot_le

theorem pairSum_split (z s v h δ) (hg : Measurable g) :
    pairSum z s v h univ g ≤ pairSum z s v h (Ici δ) g +
      ∑' j, pairSum z s v h (shellAt δ j) g := by
  refine (lintegral_mono (fun ω => split_pairs z s v h δ (raw ω) g)).trans_eq ?_
  rw [lintegral_add_left (pairSum_meas z s v h measurableSet_Ici hg),lintegral_tsum
    (fun j => (pairSum_meas z s v h (D := shellAt δ j) measurableSet_Ioc hg).aemeasurable)]
  rfl

theorem halves_sum {f : ℕ → ℝ≥0∞} {c : ℝ}
    (h : ∀ j, f j ≤ ENNReal.ofReal (c / 2^j)) :
    ∑' j, f j ≤ ENNReal.ofReal (2*c) := by
  have he : ENNReal.ofReal (2*c) = ∑' j : ℕ, ENNReal.ofReal (c / 2^j) := by
    have hd (j : ℕ) : ENNReal.ofReal (c / 2^j) = ENNReal.ofReal c / ENNReal.ofReal (2^j) :=
      ENNReal.ofReal_div_of_pos (by positivity)
    simp_rw [hd,
      ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,
      ENNReal.div_eq_inv_mul,ENNReal.inv_pow]
    rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric_two,ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat]
  exact (ENNReal.tsum_le_tsum h).trans_eq he.symm

theorem distance_sum :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ z s v h, v ∈ Icc 0 h → h ≤ ε →
      pairSum z s v h univ distanceCost ≤ ENNReal.ofReal (C*v*h) := by
  obtain ⟨δ,C,hd,hC,hc⟩ := close_counts
  obtain ⟨ε,B,he,hB,hf⟩ := far_counts hd
  refine ⟨min δ ε,B+2*C*√δ,lt_min hd he,by positivity,fun z s v h hv hh => ?_⟩
  have hv' := hv.1
  have hh' := hv'.trans hv.2
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hh
  have ht (j : ℕ) : pairSum z s v h (shellAt δ j) distanceCost ≤
      ENNReal.ofReal (C*v*h*√δ/2^j) := by
    refine (hc z s _ _ _ hv h₁ (dyad_pos hd j)).2.trans_eq ?_
    congr 1
    rw [eq_div_iff (by positivity),mul_assoc (C*v*h),dyad_sum hd]
  refine (pairSum_split z s v h δ distance_meas).trans
    ((add_le_add (hf z s v h hv h₂).2 (halves_sum ht)).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end RsaFormal.ForceFront.DiskDecision
