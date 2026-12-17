import SoftShelteringPoissonRain.Fluctuation.FiniteTime.Budget

/-! # Positive same-order increments pay exact label bins in the separated-pair rule -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Clock
open Clocks

variable {t : ℝ} {S : Scene} {Ω C : Set Pose} {z : Point} {r d : ℝ}

theorem extra {ι : Type} {f g : ι → ℝ≥0∞} (h : ∀ i, f i ≤ g i)
    {A B : Finset ι} (hs : A ⊆ B) :
    (∑ i ∈ B, f i) + ∑ i ∈ A, g i ≤ (∑ i ∈ B, g i) + ∑ i ∈ A, f i := by
  classical
  rw [← Finset.sum_sdiff (f := f) hs,← Finset.sum_sdiff (f := g) hs,
    add_assoc,add_assoc,add_comm (∑ i ∈ A, f i)]
  exact add_le_add (Finset.sum_le_sum (fun _ _ => h _)) le_rfl

theorem increment_le (h : Setup S Ω C z r d) (ht : 0 < t) (s k n) :
    low S s Ω C t z r d (n+1) k - low S s Ω C t z r d n k ≤
      ((query s Ω C z r d t).mass S (n+1)).toReal - ((query s Ω C z r d t).mass S n).toReal := by
  let Q := query s Ω C z r d
  have he (i) : total Q S t i = (Q t).mass S i := by
    have hv : (Q t).Valid := by cases s; exact miss_valid _ _ _ _ _ _; exact hit_valid h.subset _ _ _ _
    have hb : (Q t).Borel := by
      cases s
      · exact miss_borel h.domain h.target _ _ _ _
      · exact hit_borel h.domain h.target _ _ _ _
    exact eliminate (Q := Q) hv hb (query_bounded s Ω C z r d ht)
      (ordered h.domain h.target s z r d) ht S i
  have hi : poly Q S t (n+1) k + total Q S t n ≤ total Q S t (n+1) + poly Q S t n k :=
    extra (fun l => lintegral_mono (terms_le ht.le Q S l k)) (rows_mono (Nat.le_succ n))
  rw [he,he] at hi
  have hn (i) : (Q t).mass S i ≠ ⊤ := measure_ne_top _ _
  have hk (i) : poly Q S t i k ≠ ⊤ := low_fin h ht _ _ _
  have hj := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hn _,hk _⟩) hi
  rw [ENNReal.toReal_add (hk _) (hn _),ENNReal.toReal_add (hn _) (hk _)] at hj
  unfold Q at hj
  unfold low
  linarith only [hj]

def fee (S : Scene) (Ω C : Set Pose) (t : ℝ) (z : Point) (r d : ℝ) (k : ℕ) (i : Label) :=
  let f := fun n => low S i.1 Ω C t z r d n k
  match i.2 with
  | 0 => f 0
  | n+1 => f (n+1)-f n

def atAge (h : Setup S Ω C z r d) (t : ℝ) : Probe S :=
  ⟨Ω,C,ENNReal.ofReal t,z,r,d,h⟩

theorem bin_lower (h : Setup S Ω C z r d) (ht : 0 < t) (k : ℕ) (i : Label) :
    fee S Ω C t z r d k i ∈ Icc 0 ((atAge h t).weight i) := by
  rcases i with ⟨s,_|n⟩
  · rw [Probe.weight_zero]
    exact ⟨ENNReal.toReal_nonneg,low_le h ht s 0 k⟩
  · rw [Probe.weight_succ]
    exact ⟨sub_nonneg.mpr (ENNReal.toReal_mono (low_fin h ht s _ k)
      (poly_mono_n _ _ _ k (n.le_succ))),increment_le h ht s k n⟩

def counted (h : Setup S Ω C z r d) (ht : 0 < t) (k n : ℕ) :
    Probe.Lower (atAge h t) :=
  ⟨Finset.univ ×ˢ Finset.range (n+1),fee S Ω C t z r d k,fun i _ => bin_lower h ht k i⟩

theorem collected (S Ω C t z r d k s n) :
    (∑ i ∈ Finset.range (n+1), fee S Ω C t z r d k (s,i)) = low S s Ω C t z r d n k := by
  induction n with
  | zero => simp [fee]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    simp [fee]

end Clock

end RsaFormal.ForceFront.Fluctuation
