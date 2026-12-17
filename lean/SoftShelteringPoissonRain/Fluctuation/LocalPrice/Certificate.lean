import SoftShelteringPoissonRain.Fluctuation.LocalPrice.Opportunity

/-! # Table-based stopping without quadrature of any quotient by the free centre volume -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Grid TopologicalSpace
namespace LocalPrice

variable {S : Scene} {d ε : ℝ} {b : ∀ n, ℕ → Set (RowT n)}

theorem boxes_le (S : Scene) (d : ℝ) (b : ∀ n, ℕ → Set (RowT n)) (t n k) :
    quote S d b t n k ≤ price S d t n :=
  mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (measureReal_mono (inside_sub _ _ _)) (Nat.cast_nonneg _)) (Real.exp_pos _).le

/-- Rounding and quadrature need only converge for each individual
finite union. Neither the row count nor its box count needs a uniform rate. -/
def roundable (S : Scene) (d : ℝ) (b : ∀ n, ℕ → Set (RowT n))
    (L : ℕ → ℕ → ℕ → ℕ → ℝ) :=
  ∀ t n k, (∀ i, L t n k i ≤ quote S d b t n k) ∧
    Tendsto (L t n k) atTop (nhds (quote S d b t n k))

def best (L : ℕ → ℕ → ℕ → ℕ → ℝ) (t n j : ℕ) :=
  (Finset.range (j+1)).sup' (by simp) fun k =>
    (Finset.range (j+1)).sup' (by simp) (L t n k)

theorem improve {L} (h : roundable S d b L)
    (hb : ∀ n, IsTopologicalBasis (range (b n)))
    (he : ∀ t n : ℕ, iidArray (slab d t) n (frontier (closed S d t n)) = 0) :
    certified S d (best L) := by
  intro t n
  have hl (j) : best L t n j ≤ price S d t n :=
    Finset.sup'_le _ _ fun k _ => Finset.sup'_le _ _ fun i _ =>
      ((h t n k).1 i).trans (boxes_le _ _ _ _ _ _)
  refine ⟨hl,tendsto_order.mpr ⟨?_,fun _ hu => Eventually.of_forall fun j => (hl j).trans_lt hu⟩⟩
  intro a ha
  obtain ⟨k,hk⟩ := (((by_boxes hb he t n).2).eventually (lt_mem_nhds ha)).exists
  obtain ⟨i,hi⟩ := ((h t n k).2.eventually (lt_mem_nhds hk)).exists
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop i] with j hj hj'
  have h₁ := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  have h₂ := Finset.mem_range.mpr (Nat.lt_succ_of_le hj')
  exact lt_of_lt_of_le hi ((Finset.le_sup' (L t n k) h₂).trans
    (Finset.le_sup' (s := Finset.range (j+1))
      (fun k => (Finset.range (j+1)).sup' (by simp) (L t n k)) h₁))

theorem local_certificate (hd : 0 < d) (hr : enclosing S (d/2))
    (P : Division S (poses 0 d)) {L} (h : roundable S d b L)
    (hb : ∀ n, IsTopologicalBasis (range (b n)))
    (hn : ∀ t n : ℕ, iidArray (slab d t) n (frontier (closed S d t n)) = 0)
    (he : 0 < ε) :
    ∃ m, check d (best L) m ∧ (∃ t : ℕ, 0 < t ∧ start S d t m) ∧
    ∀ T, tail S T d m < ε ∧ Counts.tail S T d m / d^2 < ε := by
  obtain ⟨m,hm,_,ht,hT⟩ := exterior hd hr P (improve h hb hn) he
  exact ⟨m,hm.1,ht,hT⟩

end LocalPrice

end RsaFormal.ForceFront.Fluctuation
