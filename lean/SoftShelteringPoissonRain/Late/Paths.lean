import SoftShelteringPoissonRain.Late.Order

/-! # Whole-cell cuts and the number of simple prefixes -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Late
open Window Midpoint

open Local Targets
namespace Tiling
variable {S : Scene} {ι : Type} [Fintype ι] (G : Tiling S ι)
variable {i j : ι} {n r D : ℕ} {R A : Finset ι} {v : ℝ}

/-- Edges use actual conflict witnesses and exclude the cell itself. -/
def adjacent (i j : ι) := i ≠ j ∧ ∃ p ∈ G.cell i, ∃ q ∈ G.cell j, S.collide p q

def neighbors (i : ι) := Finset.univ.filter (G.adjacent i)

theorem neighbor : j ∈ G.neighbors i ↔ G.adjacent i j := by simp [neighbors]

theorem neighbor_rev (h : j ∈ G.neighbors i) : i ∈ G.neighbors j := by
  obtain ⟨hn,p,hp,q,hq,hc⟩ := (G.neighbor).mp h
  exact G.neighbor.mpr ⟨hn.symm,q,hq,p,hp,sym S hc⟩

def ball (R : Finset ι) : ℕ → Finset ι
  | 0 => R
  | r+1 => ball R r ∪ (ball R r).biUnion G.neighbors

theorem ball_mono (R : Finset ι) : Monotone (G.ball R) :=
  monotone_nat_of_le_succ fun r => by rw [ball]; exact Finset.subset_union_left

theorem next_mem (hi : i ∈ G.ball R r) (hj : j ∈ G.neighbors i) :
    j ∈ G.ball R (r+1) :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,hj⟩)

def patch (A : Finset ι) := ⋃ i ∈ A, G.cell i

omit [Fintype ι] in
theorem patch_meas (A : Finset ι) : MeasurableSet (G.patch A) :=
  A.measurableSet_biUnion fun i _ => G.borel i

omit [Fintype ι] in
theorem patch_sub (A : Finset ι) : G.patch A ⊆ S.F := iUnion₂_subset fun i _ => G.sub i

omit [Fintype ι] in
theorem mem_patch {p} (hi : p ∈ G.cell i) : p ∈ G.patch A ↔ i ∈ A := by
  constructor
  · intro hp
    obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp hp
    exact (G.separate h hi) ▸ hj
  · exact fun h => mem_iUnion₂.mpr ⟨i,h,hi⟩

def walk (x : Fin (n+1) → ι) := ∀ k : Fin n, x k.succ ∈ G.neighbors (x k.castSucc)

def paths (R : Finset ι) (n : ℕ) := Finset.univ.filter fun x : Fin (n+1) → ι =>
  x 0 ∈ R ∧ G.walk x ∧ Function.Injective x

theorem path_iff {x : Fin (n+1) → ι} :
    x ∈ G.paths R n ↔ x 0 ∈ R ∧ G.walk x ∧ Function.Injective x := by simp [paths]

private def extend : (n : ℕ) → (Fin (n+1) → ι) → Finset ι
  | 0, x => G.neighbors (x 0)
  | n+1, x => (G.neighbors (x (Fin.last _))).erase (x (Fin.last n).castSucc)

private theorem extend_card (hd : ∀ i, (G.neighbors i).card ≤ D)
    {x : Fin (n+1) → ι} (h : G.walk x) :
    (G.extend n x).card ≤ if n = 0 then D else D-1 := by
  cases n with
  | zero => exact hd _
  | succ n =>
    have ha := G.neighbor_rev (h (Fin.last n))
    rw [Fin.succ_last] at ha
    rw [extend,Finset.card_erase_of_mem ha]
    exact Nat.sub_le_sub_right (hd _) 1

private theorem extend_mem {x : Fin (n+2) → ι} (h : G.walk x) (hi : Function.Injective x) :
    x (Fin.last _) ∈ G.extend n (fun i => x i.castSucc) := by
  have he := h (Fin.last n)
  rw [Fin.succ_last] at he
  cases n with
  | zero => exact he
  | succ n =>
    rw [extend]
    exact Finset.mem_erase.mpr ⟨hi.ne (Fin.castSucc_lt_last _).ne',he⟩

private theorem paths_step (R : Finset ι) (hd : ∀ i, (G.neighbors i).card ≤ D)
    (n : ℕ) : (G.paths R (n+1)).card ≤ (G.paths R n).card * (if n = 0 then D else D-1) := by
  let g (x : Fin (n+2) → ι) : Σ _ : Fin (n+1) → ι, ι :=
    ⟨fun i => x i.castSucc,x (Fin.last _)⟩
  calc
    _ ≤ ((G.paths R n).sigma (G.extend n)).card := by
      apply Finset.card_le_card_of_injOn g
      · intro x hx
        obtain ⟨hx,hw,hi⟩ := G.path_iff.mp hx
        refine Finset.mem_sigma.mpr ⟨G.path_iff.mpr ⟨hx,?_,hi.comp (Fin.castSucc_injective _)⟩,
          G.extend_mem hw hi⟩
        intro k
        simpa only [g,Fin.castSucc_succ] using hw k.castSucc
      · intro x _ y _ he
        have h₁ : (fun i : Fin (n+1) => x i.castSucc) = fun i => y i.castSucc :=
          congrArg Sigma.fst he
        have h₂ : x (Fin.last _) = y (Fin.last _) := congrArg (fun z => z.2) he
        funext k
        exact Fin.lastCases h₂ (congrFun h₁) k
    _ ≤ _ := by
      rw [Finset.card_sigma]
      exact (Finset.sum_le_sum (fun x hx => G.extend_card hd (G.path_iff.mp hx).2.1)).trans_eq
        (by simp)

theorem paths_card (R : Finset ι) (hd : ∀ i, (G.neighbors i).card ≤ D) (r : ℕ) :
    (G.paths R (r+1)).card ≤ R.card * D * (D-1)^r := by
  have h₀ : (G.paths R 0).card ≤ R.card := by
    refine Finset.card_le_card_of_injOn (fun x => x 0)
      (fun _ hx => (G.path_iff.mp hx).1) ?_
    intro x _ y _ h
    funext i
    rw [show i = 0 by omega]
    exact h
  induction r with
  | zero =>
    simpa using (G.paths_step R hd 0).trans (Nat.mul_le_mul_right D h₀)
  | succ r ih =>
    rw [pow_succ,← mul_assoc]
    exact (G.paths_step R hd _).trans (Nat.mul_le_mul_right (D-1) ih)

end Tiling
end RsaFormal.ForceFront.Late
