import SoftShelteringPoissonRain.Fluctuation.FiniteTime.Integral

/-! # Every nonzero prefix term uses only labels strictly before the deadline -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Clock
open Clocks

variable {S : Scene} {Q : Task} {t : ℝ} {m k : ℕ} {x : RowT (k+1)} {X : Sky}

def boundedAt (Q : Task) (t : ℝ) := Q.A ⊆ earlier t ∧ Q.mark ⊆ earlier t

theorem before (h : boundedAt Q t) (he : Q.gain S x X) : Task.cutoff x < t := by
  by_contra! hn
  apply he.2
  constructor
  · rcases he.1.1 with hp|⟨p,hp,ha⟩
    · exact .inl hp
    · exact .inr ⟨p,⟨hp,(show p.2 < t from h.2 ha).trans_le hn⟩,ha⟩
  · intro p hp ha
    obtain ⟨q,hq,ht,hc⟩ := he.1.2 p hp ha
    exact ⟨q,⟨hq,ht.trans_lt ((show p.2 < t from h.1 ha).trans_le hn)⟩,ht,hc⟩

theorem gain_cut (hb : Q.Borel) (h : boundedAt Q t) (hn : Q.delta S x ≠ 0) :
    Task.cutoff x < t := by
  have he : storm {ω | Q.gain S x (raw ω)} ≠ 0 := by rw [Task.gain_prob hb]; exact hn
  obtain ⟨ω,hω⟩ := nonempty_of_measure_ne_zero he
  exact before h hω

theorem within {l : List ℕ} {a : RowT (Task.size l)} (hb : Q.Borel) (h : boundedAt Q t)
    (hn : Task.term S l Q a ≠ 0) : ∀ i, (a i).2 < t := by
  induction l generalizing Q with
  | nil => exact fun i => Fin.elim0 i
  | cons k l ih =>
    let b := Task.front (k := k+1) (n := Task.size l) a
    let c := Task.back (k := k+1) (n := Task.size l) a
    rw [Task.term] at hn
    by_cases he : Q.legal S b
    · rw [ite_eq_left he] at hn
      have ht := gain_cut (x := b) (S := S) hb h (left_ne_zero_of_mul hn)
      have hc : boundedAt (Q.next S b) t :=
        ⟨fun p hp => hp.2.1.trans ht,fun _ h => h.elim⟩
      have hu := ih (a := c) (hb.next S b) hc (right_ne_zero_of_mul hn)
      intro i
      exact Fin.addCases (m := k+1) (n := Task.size l)
        (motive := fun i => (a i).2 < t) (fun j =>
          (he.ends (show b j ∈ range b from ⟨j,rfl⟩)).trans_lt ht) hu i
    · rw [ite_eq_right he] at hn
      exact (hn rfl).elim

theorem finish_last (u : Vec (m+1)) : finish u = Clocks.clock u (Fin.last m) := by
  have he : Finset.Iic (Fin.last m) = Finset.univ := by ext; simp [Fin.le_last]
  rw [Clocks.clock,he]; rfl

theorem finish_lt {l} (a : vector (Task.size l)) (σ : Order (Task.size l))
    (u : Vec (Task.size l)) (hb : Q.Borel) (h : boundedAt Q t) (ht : 0 < t)
    (hn : Task.term S l Q (join a (Clocks.clock u ∘ σ.symm)) ≠ 0) : finish u < t := by
  have he (i) : Clocks.clock u i < t := by
    simpa only [Clocks.join,Function.comp_apply,Equiv.symm_apply_apply] using within hb h hn (σ i)
  suffices ∀ (m : ℕ) (v : Vec m), (∀ i, Clocks.clock v i < t) → finish v < t from this _ _ he
  rintro (_|m) v h
  · simpa [finish] using ht
  · rw [finish_last]; exact h _

end Clock

end RsaFormal.ForceFront.Fluctuation
