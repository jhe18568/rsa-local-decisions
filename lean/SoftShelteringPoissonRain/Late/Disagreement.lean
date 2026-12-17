import SoftShelteringPoissonRain.Late.Paths

/-! # The earliest differing input in each cell gives a simple path -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Late
open Window Midpoint

open Local Targets

def side (U : Set Pose) (b : Bool) : Set Pose := if b then U else univ

def takes (S : Scene) (U : Set Pose) (a : Rain) (b : Bool) (j : Fin a.1) :=
  j ∈ winners S.window.C (Prod.fst ⁻¹' side U b) a.2

def differs (S : Scene) (U : Set Pose) (a : Rain) (j : Fin a.1) :=
  ∃ b, takes S U a b j ∧ ¬ takes S U a (!b) j

theorem differs_iff (S : Scene) (U : Set Pose) (a : Rain) (j : Fin a.1) :
    differs S U a j ↔ ¬ (takes S U a false j ↔ takes S U a true j) := by
  constructor
  · rintro ⟨b,h,h'⟩ e
    cases b
    · exact h' (e.mp h)
    · exact h' (e.mpr h)
  · intro h
    by_cases h₀ : takes S U a false j
    · exact ⟨false,h₀,fun h₁ => h (iff_of_true h₀ h₁)⟩
    · exact ⟨true,by_contra fun h₁ => h (iff_of_false h₀ h₁),h₀⟩

theorem takes_meas {S : Scene} {U : Set Pose} (hU : MeasurableSet U) {n} (j : Fin n)
    (b : Bool) : MeasurableSet {x : Row Pose n | takes S U ⟨n,x⟩ b j} := by
  have hs : MeasurableSet (side U b) := by cases b <;> simp [side,hU]
  exact winner_meas S.window.C _ (hs.preimage measurable_fst) j

theorem earlier {S : Scene} {U : Set Pose} {a : Rain} {j : Fin a.1}
    (hj : differs S U a j) (hp : (a.2 j).1 ∈ U) :
    ∃ k, differs S U a k ∧ (a.2 k).2 < (a.2 j).2 ∧ S.collide (a.2 j).1 (a.2 k).1 := by
  obtain ⟨b,hb,hn⟩ := hj
  have hd : (a.2 j).1 ∈ side U (!b) := by cases b <;> simp [side,hp]
  have he := ((wins _ _ _ _).mp hb).2
  unfold takes at hn
  rw [wins _ _ _ j] at hn
  have hf := not_and.mp hn hd
  push Not at hf
  obtain ⟨k,hk,ht,hit⟩ := hf
  refine ⟨k,⟨!b,hk,?_⟩,ht,hit⟩
  rw [Bool.not_not]
  exact fun h => he k h ht hit

namespace Tiling
variable {S : Scene} {ι : Type} (G : Tiling S ι)
variable {i j : ι} {n r d : ℕ} {R : Finset ι} {U : Set Pose} {a : Rain} {l : Fin a.1}

/-- Earliest among *all* differences in cell i, in either direction. -/
def first (U : Set Pose) (a : Rain) (i : ι) (l : Fin a.1) :=
  differs S U a l ∧ (a.2 l).1 ∈ G.cell i ∧
    ∀ k, differs S U a k → (a.2 k).1 ∈ G.cell i → (a.2 l).2 ≤ (a.2 k).2

theorem first_exists (hl : differs S U a l) (hp : (a.2 l).1 ∈ G.cell i) :
    ∃ k, G.first U a i k := by
  let B := Finset.univ.filter (fun k => differs S U a k ∧ (a.2 k).1 ∈ G.cell i)
  have hm (k) : k ∈ B ↔ differs S U a k ∧ (a.2 k).1 ∈ G.cell i := by simp [B]
  obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image B (fun k => (a.2 k).2)
    ⟨l,(hm _).mpr ⟨hl,hp⟩⟩
  exact ⟨k,((hm _).mp hk).1,((hm _).mp hk).2,fun m h₁ h₂ => hmin m ((hm _).mpr ⟨h₁,h₂⟩)⟩

variable [Fintype ι]

theorem first_step (hs : inside (S.F ×ˢ Ioo 0 S.T) a) (hl : G.first U a i l)
    (hU : G.cell i ⊆ U) :
    ∃ j k, j ∈ G.neighbors i ∧ G.first U a j k ∧ (a.2 k).2 < (a.2 l).2 := by
  obtain ⟨m,hm,ht,hit⟩ := earlier hl.1 (hU hl.2.1)
  obtain ⟨j,hj⟩ := G.cover _ (hs m).1
  have hn : i ≠ j := fun he => ht.not_ge (hl.2.2 m hm (he.symm ▸ hj))
  obtain ⟨k,hk⟩ := G.first_exists hm hj
  exact ⟨j,k,G.neighbor.mpr ⟨hn,_,hl.2.1,_,hj,hit⟩,hk,(hk.2.2 m hm hj).trans_lt ht⟩

/-- If the cut contains the first r neighborhoods, every root discrepancy
forces r+2 successful inputs in strictly decreasing time. -/
theorem trace (hs : inside (S.F ×ˢ Ioo 0 S.T) a)
    (hU : G.patch (G.ball R r) ⊆ U) (hi : i ∈ G.ball R d)
    (hl : G.first U a i l) (hd : d+n ≤ r+1) :
    ∃ (x : Fin (n+1) → ι) (y : Fin (n+1) → Fin a.1), x 0 = i ∧ y 0 = l ∧ G.walk x ∧
      (∀ k, G.first U a (x k) (y k)) ∧ StrictAnti (fun k => (a.2 (y k)).2) := by
  induction n generalizing i d l with
  | zero =>
    exact ⟨fun _ => i,fun _ => l,rfl,rfl,fun k => Fin.elim0 k,fun _ => hl,
      Fin.strictAnti_iff_succ_lt.mpr fun k => Fin.elim0 k⟩
  | succ n ih =>
    have h₁ : i ∈ G.ball R r := G.ball_mono R (by omega : d ≤ r) hi
    obtain ⟨j,k,hj,hk,ht⟩ := G.first_step hs hl
      (fun _ hp => hU ((G.mem_patch hp).mpr h₁))
    obtain ⟨x,y,hx,hy,hw,hf,ha⟩ := ih (G.next_mem hi hj) hk (by omega)
    refine ⟨Fin.cons i x,Fin.cons l y,Fin.cons_zero _ _,Fin.cons_zero _ _,?_,?_,
      Fin.strictAnti_iff_succ_lt.mpr ?_⟩
    · intro m
      cases m using Fin.cases with
      | zero => simpa [hx] using hj
      | succ m => simpa [Fin.castSucc_succ] using hw m
    · exact Fin.forall_fin_succ.mpr ⟨by simpa using hl,fun m => by simpa using hf m⟩
    · intro m
      cases m using Fin.cases with
      | zero => simpa [hy] using ht
      | succ m => simpa [Fin.castSucc_succ] using ha m.castSucc_lt_succ

omit [Fintype ι] in
theorem trace_injective {x : Fin n → ι} {y : Fin n → Fin a.1}
    (hf : ∀ k, G.first U a (x k) (y k))
    (ha : StrictAnti (fun k => (a.2 (y k)).2)) : Function.Injective x := by
  intro j k he
  apply ha.injective
  exact le_antisymm ((hf j).2.2 _ (hf k).1 (he.symm ▸ (hf k).2.1))
    ((hf k).2.2 _ (hf j).1 (he ▸ (hf j).2.1))

end Tiling
end RsaFormal.ForceFront.Late
