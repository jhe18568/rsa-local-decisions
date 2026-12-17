import SoftShelteringPoissonRain.Fluctuation.Lattice.Color

/-! # Charging a fixed late path without conditioning on how it was found -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Grid

def visited {k} (r : Route k) := (Finset.range (k+1)).image (path 0 r)

def late (S : Scene) (z : Point) (d t : ℝ) (k : ℕ) :=
  ⋃ r : Route k, {ω | (visited r).card = k+1 ∧ allTests S z d t (visited r) (raw ω)}

def lateCost (p : ℝ) (j : ℕ) := 8^(j-1)*p^((j:ℝ)/9)

variable {S : Scene} {z : Point} {d t : ℝ} {m n k : ℕ} {x : Track} {ω : Sample}

theorem risk_unit (S : Scene) (d t) : (risk S d t).toReal ∈ Icc (0:ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg,measureReal_le_one⟩

theorem class_bound (S : Scene) (z : Point) (hd : 0 < d) (t : ℝ) (I : Finset Site) :
    storm.real {ω | allTests S z d t I (raw ω)} ≤ (risk S d t).toReal ^ ((I.card:ℝ)/9) := by
  obtain ⟨J,hs,hj,he⟩ := large_class I
  refine le_trans (b := storm.real {ω | allTests S z d t J (raw ω)})
    (measureReal_mono fun _ h _ hi => h _ (hs hi)) ?_
  rw [measureReal_def,all_prob S z hd t J he,ENNReal.toReal_pow,← Real.rpow_natCast]
  have h : (I.card:ℝ) ≤ 9*J.card := by exact_mod_cast hj
  exact Real.rpow_le_rpow_of_exponent_ge_of_imp (risk_unit _ _ _).1 (risk_unit _ _ _).2
    (by linarith) (fun _ h' => by linarith [Nat.cast_nonneg (α := ℝ) I.card])

theorem late_bound (S : Scene) (z : Point) (hd : 0 < d) (t : ℝ) (k : ℕ) :
    storm.real (late S z d t k) ≤ lateCost (risk S d t).toReal (k+1) := by
  refine (measureReal_iUnion_fintype_le _).trans (le_trans
    (b := ∑ _r : Route k, (risk S d t).toReal ^ (((k+1:ℕ):ℝ)/9)) (Finset.sum_le_sum ?_) ?_)
  · intro r _
    by_cases he : (visited r).card = k+1
    · simpa only [he,true_and] using class_bound S z hd t (visited r)
    · simp only [he,false_and,ofPred_false,measureReal_empty]
      exact Real.rpow_nonneg ENNReal.toReal_nonneg _
  · simp [moves_card,lateCost]

def reliable (S : Scene) (z : Point) (d t : ℝ) (X : Sky) :=
  ∀ i : Site, ∀ Y ⊆ X, X ∩ space (patch (centre z d i) d 1) ⊆ Y →
    ∀ p ∈ winnersAt S Y, p.1 ∈ cell z d i → t ≤ p.2 → localTest S z d t i X

theorem reliable_ae (hd : 0 < d) (hr : enclosing S (d/2)) (z : Point) (t : ℝ) :
    ∀ᵐ ω ∂storm, reliable S z d t (raw ω) :=
  ae_all_iff.mpr fun i => Test.test_uniform (poses_bounded _ _) (poses_meas _ _)
    (in_halo hd z i) (fun _ hp _ hq => halo_blocker hd hr z i hp hq) t

theorem Trail.late (h : Trail z d (winnersAt S (raw ω) ∪ winnersAt S (crop z d n (raw ω))) m x)
    (h₀ : loc z d (x 0) = 0) (hs : raw ω ⊆ space plane) (hd : 0 < d)
    (hr : reliable S z d t (raw ω)) (hk : k ≤ m) (hc : k < n)
    (hv : ∀ l ≤ k, t ≤ (x l).2) : ω ∈ Grid.late S z d t k := by
  obtain ⟨r,hr'⟩ := h.routes hk
  rw [h₀] at hr'
  refine mem_iUnion.mpr ⟨r,?_,?_⟩
  · rw [visited,Finset.card_image_iff.mpr,Finset.card_range]
    intro i hi j hj he
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [hr' i hi',hr' j hj'] at he
    exact h.inj i (hi'.trans hk) j (hj'.trans hk) he
  · intro i hi
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hi
    have hl' := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
    rw [hr' l hl']
    have hm := h.mem l (hl'.trans hk)
    have hp := key_mem hd z (hs (survivors S z d n _ hm))
    have ha := h.depth h₀ (hl'.trans hk)
    rcases hm with hm|hm
    · exact hr _ _ Subset.rfl inter_subset_left _ hm hp (hv _ hl')
    · exact hr _ _ inter_subset_left
        (fun _ he => ⟨he.1,in_patch hd z (show rad (loc z d (x l)) + 1 ≤ n by omega) he.2⟩)
        _ hm hp (hv _ hl')

end Grid

end RsaFormal.ForceFront.Fluctuation
