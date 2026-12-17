import SoftShelteringPoissonRain.Positive.Tensor

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Clocks
variable {m : ℕ} {p : Vec (m+1)} {d : ℕ → Vec (m+1)} {J : Finset ℕ}

theorem recurrence (hp : positive p) (hd : ∀ j ∈ J, ∀ i, 0 ≤ d j i) :
    H p d J =
      (H (tail p) (tailD d) J + ∑ i ∈ J, ENNReal.ofReal (headD d i) * H p d (J.erase i)) /
        ENNReal.ofReal (rate (p 0) (headD d) J) := by
  let a := rate (p 0) (headD d) J
  have hd' : ∀ j ∈ J, 0 ≤ headD d j := fun j h => hd j h 0
  have ha : 0 < a := rate_pos (hp 0) hd'
  rw [ENNReal.eq_div_iff (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top,
    H_inner,← lintegral_const_mul _ (inner_meas _ _ _)]
  let f := fun u => ENNReal.ofReal (val (tail p) (tailD d) J u)
  let g := fun i u => ENNReal.ofReal (headD d i) * inner p d (J.erase i) u
  have he : (∫⁻ u, ENNReal.ofReal a * inner p d J u ∂iidArray times m) =
      ∫⁻ u, f u + ∑ i ∈ J, g i u ∂iidArray times m := by
    apply lintegral_congr_ae
    filter_upwards [positive_ae m] with u hu
    have hc := cost_nn (p := tail p) (fun i => (hp i.succ).le) hu
    have h₁ (j) (hj : j ∈ J) := cost_nn (p := tailD d j) (fun i => hd j hj i.succ) hu
    have h := line_relation (hp 0) hc hd' h₁
    have h₀ : line (p 0) (cost (tail p) u) (headD d)
        (fun j => cost (tailD d j) u) J 0 = val (tail p) (tailD d) J u := by
      simp [line,val]
    rw [h₀] at h
    exact h
  have hf : Measurable f := (val_cont _ _ _).measurable.ennreal_ofReal
  have hg (i) : Measurable (g i) := measurable_const.mul (inner_meas _ _ _)
  rw [he,lintegral_add_left hf,lintegral_finsetSum J (fun i _ => hg i)]
  apply congrArg (_ + ·)
  exact Finset.sum_congr rfl fun i _ =>
    (lintegral_const_mul _ (inner_meas _ _ _)).trans (by rw [← H_inner])

/-- Each recursive call either consumes a column or erases a pending
row within that column. All operations are nonnegative. -/
def solve : (m : ℕ) → Vec m → (ℕ → Vec m) → Finset ℕ → ℝ≥0∞
  | 0,_,_,J => if J = ∅ then 1 else 0
  | m+1,p,d,J =>
    (solve m (tail p) (tailD d) J + ∑ i ∈ J.attach, ENNReal.ofReal (headD d i) *
      solve (m+1) p d (J.erase i)) / ENNReal.ofReal (rate (p 0) (headD d) J)
termination_by m _ _ J => m + J.card
decreasing_by
  · omega
  · have hh := Finset.card_erase_lt_of_mem i.property
    omega

theorem exact {m} {p : Vec m} {d : ℕ → Vec m} {J : Finset ℕ}
    (hp : positive p) (hd : ∀ j ∈ J, ∀ i, 0 ≤ d j i) : H p d J = solve m p d J := by
  induction m generalizing J with
  | zero => rw [H_nil,solve]
  | succ m ih =>
    induction J using Finset.strongInductionOn with
    | _ J hs =>
      rw [recurrence hp hd,solve,← Finset.sum_attach J (fun i =>
        ENNReal.ofReal (headD d i) * H p d (J.erase i))]
      congr 2
      · exact ih (fun i => hp i.succ) (fun j h i => hd j h i.succ)
      · exact Finset.sum_congr rfl fun i _ =>
          congrArg (_ * ·) (hs _ (Finset.erase_ssubset i.property)
            (fun j h => hd j (Finset.mem_erase.mp h).2))

end Clocks

end RsaFormal.ForceFront.Positive
