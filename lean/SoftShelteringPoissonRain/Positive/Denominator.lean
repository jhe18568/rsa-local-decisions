import SoftShelteringPoissonRain.Positive.Eliminate

/-! # A vanishing segment rate on a nonzero ordered term forces infinite mass -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Clocks
open Real
variable {m : ℕ} {p u : Vec m} {d : ℕ → Vec m} {J : Finset ℕ}

def ray (u : Vec m) (k : Fin m) (i : Fin m) :=
  if i = k then Ioi (u i) else Ioo (u i) (u i+1)

theorem ray_meas (u : Vec m) (k : Fin m) : MeasurableSet (univ.pi (ray u k)) := by
  apply MeasurableSet.univ_pi
  intro i
  unfold ray
  split
  · exact measurableSet_Ioi
  · exact measurableSet_Ioo

theorem ray_volume (hu : positive u) (k : Fin m) :
    iidArray times m (univ.pi (ray u k)) = ⊤ := by
  rw [iidArray,Measure.pi_pi]
  have he (i : Fin m) : times (ray u k i) = if i = k then ⊤ else 1 := by
    have hs : ray u k i ⊆ Ioi (0:ℝ) := by
      intro x hx
      unfold ray at hx
      split at hx
      · exact (hu i).trans hx
      · exact (hu i).trans hx.1
    rw [times,Measure.restrict_apply' measurableSet_Ioi,inter_eq_self_of_subset_left hs]
    unfold ray
    split <;> simp [Real.volume_Ioi,Real.volume_Ioo]
  simp [he]

theorem ray_lower (hp : ∀ i, 0 ≤ p i) (hd : ∀ j ∈ J, ∀ i, 0 ≤ d j i)
    (hu : positive u) {k : Fin m} (hk : p k = 0) {v : Vec m} (hv : v ∈ univ.pi (ray u k)) :
    exp (-cost p (fun i => u i+1)) * ∏ j ∈ J, (1 - exp (-cost (d j) u)) ≤ val p d J v := by
  have h₀ (i) : u i ≤ v i := by
    have hi := hv i trivial
    unfold ray at hi
    split at hi
    · exact (show u i < v i from hi).le
    · exact hi.1.le
  have h₁ : cost p v ≤ cost p (fun i => u i+1) := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i = k
    · simp [hi,hk]
    have h := hv i trivial
    rw [ray,ite_eq_right hi] at h
    exact mul_le_mul_of_nonneg_left h.2.le (hp i)
  have h₂ j hj : cost (d j) u ≤ cost (d j) v :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h₀ i) (hd j hj i)
  have h₃ j hj : 0 ≤ 1 - exp (-cost (d j) u) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (cost_nn (hd j hj) hu)))
  exact mul_le_mul (exp_le_exp.mpr (neg_le_neg h₁))
    (Finset.prod_le_prod₀ h₃ fun j hj => sub_le_sub_left (exp_le_exp.mpr (neg_le_neg (h₂ j hj))) _)
    (Finset.prod_nonneg h₃) (exp_pos _).le

theorem rate_zero (hp : ∀ i, 0 ≤ p i) (hd : ∀ j ∈ J, ∀ i, 0 ≤ d j i)
    (hk : ∃ i, p i = 0) (h : 0 < H p d J) : H p d J = ⊤ := by
  obtain ⟨k,hk⟩ := hk
  have he : ∃ u : Vec m, positive u ∧ 0 < val p d J u := by
    by_contra! hn
    refine h.ne' ((lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero)
    filter_upwards [positive_ae m] with u hu
    exact ENNReal.ofReal_of_nonpos (hn u hu)
  obtain ⟨u,hu,hw⟩ := he
  let c := exp (-cost p (fun i => u i+1)) * ∏ j ∈ J, (1 - exp (-cost (d j) u))
  have hc : 0 < c :=
    mul_pos (exp_pos _) (pos_of_mul_pos_right hw (exp_pos _).le)
  have hle : (∫⁻ _ in univ.pi (ray u k), ENNReal.ofReal c ∂iidArray times m) ≤ H p d J := by
    refine le_trans (setLIntegral_mono' (ray_meas u k) (g := fun x => ENNReal.ofReal (val p d J x))
      (fun v hv => ENNReal.ofReal_le_ofReal (ray_lower hp hd hu hk hv))) ?_
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  rw [setLIntegral_const,ray_volume hu,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at hle
  exact top_unique hle

/-- The zero-rate convention is justified by Tonelli whenever the
unintegrated term is a submass of a probability. -/
def guarded (p : Vec m) (d : ℕ → Vec m) (J : Finset ℕ) :=
  if positive p then solve m p d J else 0

theorem safe (hp : ∀ i, 0 ≤ p i) (hd : ∀ j ∈ J, ∀ i, 0 ≤ d j i)
    (hf : H p d J ≠ ⊤) : H p d J = guarded p d J := by
  rw [guarded]
  split
  · exact exact ‹positive p› hd
  · rename_i h
    have hk : ∃ i, p i = 0 := by
      by_contra! hh
      exact h (fun i => lt_of_le_of_ne (hp i) (hh i).symm)
    exact not_ne_iff.mp fun hn => hf (rate_zero hp hd hk (pos_iff_ne_zero.mpr hn))

end Clocks

end RsaFormal.ForceFront.Positive
