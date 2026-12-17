import SoftShelteringPoissonRain.Fluctuation.Lattice.Disagreement

/-! # Encoding a deterministic prefix by one starting site and eight choices per step -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Grid

abbrev Route (k : ℕ) := Fin k → Step

def path {k} (i : Site) (r : Route k) (l : ℕ) :=
  i + ∑ a ∈ Finset.range l, if h : a < k then (r ⟨a,h⟩).val else 0

theorem route_count (k) : Fintype.card (Route k) = 8^k := by
  rw [Fintype.card_fun,step_count,Fintype.card_fin]

variable {S : Scene} {z : Point} {d : ℝ} {X W : Sky} {m n k : ℕ} {x : Track} {T : ℝ≥0∞}

theorem Trail.routes (h : Trail z d W m x) (hk : k ≤ m) :
    ∃ r : Route k, ∀ l ≤ k, path (loc z d (x 0)) r l = loc z d (x l) := by
  let f := fun l => loc z d (x l)
  have hm (i : Fin k) : f (i.val+1)-f i.val ∈ moves := by
    rw [moves,Finset.mem_erase,mem_sites]
    exact ⟨sub_ne_zero.mpr fun he => Nat.succ_ne_self i.val
      (h.inj _ (by omega) _ (by omega) he),h.adj _ (by omega)⟩
  let r : Route k := fun i => ⟨_,hm i⟩
  refine ⟨r,fun l hl => ?_⟩
  change path (f 0) r l = f l
  induction l with
  | zero => simp [path]
  | succ l ih =>
    specialize ih (by omega)
    rw [path,Finset.sum_range_succ,dite_eq_left (by omega),← add_assoc]
    rw [path] at ih
    rw [ih]
    exact add_sub_cancel _ _

theorem Trail.descend (h : Trail z d W m x) (hx : W ⊆ X) (hp : W ⊆ space plane)
    (ht : W ⊆ univ ×ˢ Ioi (0:ℝ)) (hd : 0 < d)
    {a : ℕ → Site} {v : ℝ} (hk : k ≤ m) (ha : ∀ i ≤ k, a i = loc z d (x i))
    (hv : (x 0).2 < v) : descends (fun i => cell z d (a i)) (k+1) 0 v X := by
  have hc (i) (hi : i ≤ k) : (x i).1 ∈ cell z d (a i) :=
    (key_eq hd _ _ _).mpr ⟨hp (h.mem _ (hi.trans hk)),(ha i hi).symm⟩
  induction k generalizing m x v a with
  | zero =>
    exact ⟨x 0,hx (h.mem 0 hk),⟨hc _ le_rfl,(ht (h.mem 0 hk)).2,hv⟩,trivial⟩
  | succ k ih =>
    refine descends_prepend (hx (h.mem 0 (by omega))) (hc 0 (by omega)) hv
      (ht (h.mem 0 (by omega))).2 ?_
    have h' := h.drop (k := 1) (by omega)
    have ha' (i : ℕ) (hi : i ≤ k) : a (i+1) = loc z d (x (1+i)) := by
      rw [Nat.add_comm 1]; exact ha _ (by omega)
    exact ih h' (by omega) ha' (h.falls 0 (by omega)) (fun i hi =>
      (key_eq hd _ _ _).mpr ⟨hp (h'.mem i (by omega)),(ha' i hi).symm⟩)

end Grid

end RsaFormal.ForceFront.Fluctuation
