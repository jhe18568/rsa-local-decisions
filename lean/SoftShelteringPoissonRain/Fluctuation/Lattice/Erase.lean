import SoftShelteringPoissonRain.Fluctuation.Lattice.Capacity

/-! # Erasing cell loops by retaining the last visit, preserving time descent -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Grid

abbrev Track := ℕ → Atom

def loc (z : Point) (d : ℝ) (p : Atom) := key z d p.1

structure Trail (z : Point) (d : ℝ) (W : Sky) (m : ℕ) (x : Track) : Prop where
  mem : ∀ i ≤ m, x i ∈ W
  falls : ∀ i < m, (x (i+1)).2 < (x i).2
  adj : ∀ i < m, rad (loc z d (x (i+1)) - loc z d (x i)) ≤ 1
  inj : ∀ i ≤ m, ∀ j ≤ m, loc z d (x i) = loc z d (x j) → i = j

def escape (z : Point) (d : ℝ) (W : Sky) (n : ℕ) (p : Atom) :=
  ∃ (m : ℕ) (x : Track), Trail z d W m x ∧ loc z d (x 0) = loc z d p ∧
    (x 0).2 ≤ p.2 ∧ n < rad (loc z d (x m))

variable {z : Point} {d : ℝ} {W : Sky} {m n k : ℕ} {x : Track} {p q : Atom}

theorem Trail.depth (h : Trail z d W m x) (hz : loc z d (x 0) = 0) (hk : k ≤ m) :
    rad (loc z d (x k)) ≤ k := by
  induction k with
  | zero => simp [hz]
  | succ k ih =>
    have ht := rad_add (loc z d (x (k+1)) - loc z d (x k)) (loc z d (x k))
    rw [sub_add_cancel] at ht
    exact ht.trans ((add_le_add (h.adj k hk) (ih (by omega))).trans_eq (Nat.add_comm _ _))

theorem Trail.earlier (h : Trail z d W m x) (hk : k ≤ m) : (x k).2 ≤ (x 0).2 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (h.falls k hk).le.trans (ih (by omega))

theorem Trail.drop (h : Trail z d W m x) (hk : k ≤ m) :
    Trail z d W (m-k) (fun i => x (k+i)) :=
  ⟨fun i hi => h.mem _ (by omega),fun i hi => h.falls (k+i) (by omega),
    fun i hi => h.adj (k+i) (by omega),fun i hi j hj e =>
      Nat.add_left_cancel (h.inj _ (by omega) _ (by omega) e)⟩

def cons (p : Atom) (x : Track) : Track
  | 0 => p
  | i+1 => x i

theorem Trail.extend (h : Trail z d W m x) (hp : p ∈ W) (ht : (x 0).2 < p.2)
    (ha : rad (loc z d (x 0) - loc z d p) ≤ 1)
    (hf : ∀ i ≤ m, loc z d (x i) ≠ loc z d p) :
    Trail z d W (m+1) (cons p x) := by
  constructor
  · rintro (_|i) hi
    · exact hp
    · exact h.mem i (by omega)
  · rintro (_|i) hi
    · exact ht
    · exact h.falls i (by omega)
  · rintro (_|i) hi
    · exact ha
    · exact h.adj i (by omega)
  · rintro (_|i) hi (_|j) hj he
    · rfl
    · exact (hf j (by omega) he.symm).elim
    · exact (hf i (by omega) he).elim
    · exact congrArg Nat.succ (h.inj i (by omega) j (by omega) he)

theorem escape_step (hp : p ∈ W) (ht : q.2 < p.2)
    (ha : rad (loc z d q - loc z d p) ≤ 1)
    (h : escape z d W n q) : escape z d W n p := by
  obtain ⟨m,x,h,hq,he,hn⟩ := h
  by_cases hf : ∀ i ≤ m, loc z d (x i) ≠ loc z d p
  · rw [← hq] at ha
    exact ⟨m+1,cons p x,h.extend hp (he.trans_lt ht) ha hf,rfl,le_rfl,hn⟩
  push Not at hf
  obtain ⟨i,hi,hf⟩ := hf
  exact ⟨m-i,_,h.drop hi,hf,(h.earlier hi).trans (he.trans ht.le),by
    rw [Nat.add_sub_of_le hi]; exact hn⟩

end Grid

end RsaFormal.ForceFront.Fluctuation
