import SoftShelteringPoissonRain.Positive.Order

/-! # From a successful test to the shortest real prefix and back -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Task
variable {S : Scene} {X : Sky} {Q : Task} {k n m : ℕ} {x : RowT (k+1)}

structure Sees (Q : Task) (S : Scene) : Prop where
  hits : ∀ p ∈ Q.mark, p.1 ∈ Q.D → p.1 ∈ Q.V
  blocks : ∀ p ∈ Q.A, ∀ q ∈ Q.D, S.collide p.1 q → q ∈ Q.V

def localList (Q : Task) (S : Scene) (X : Sky) := Q.kept S X ∩ space Q.V

theorem pass.localizes (hp : Q.pass S X) (hv : Q.Sees S) :
    Q.enough S X (Q.localList S X) := by
  constructor
  · refine hp.1.imp_right ?_
    rintro ⟨p,hp,hm⟩
    exact ⟨p,⟨hp,hv.hits p hm hp.1.2⟩,hm⟩
  · intro p h h'
    obtain ⟨q,hq,ht,hc⟩ := hp.2 _ h h'
    exact ⟨q,⟨hq,hv.blocks p h' q.1 hq.1.2 hc⟩,ht,hc⟩

theorem finite_list (hb : MeasurableSet Q.V) (hf : Bornology.IsBounded Q.V)
    (hx : Causal S X) (hd : Distinct X) : (Q.localList S X).Finite := by
  let U := {S with F := Q.V, borel := hb, bounded := hf}
  obtain ⟨N,hN⟩ := U.packing
  by_contra hi
  obtain ⟨A,hA,he⟩ := Set.Infinite.exists_subset_card_eq hi (N+1)
  let e := (A.equivFinOfCardEq he).symm
  have hc : compatible U.window.C ⟨N+1,fun i => (e i).val⟩ :=
    fun i j hn => winners_compatible (S := S) (hx.sub inter_subset_left) (hd.mono inter_subset_left)
      (hA (e i).2).1 (hA (e j).2).1 (fun he => hn (e.injective (Subtype.ext he)))
  exact Nat.not_succ_le_self N (hN _ hc (fun i => (hA (e i).2).2))

theorem extract (hv : Q.Sees S) (hb : MeasurableSet Q.V) (hf : Bornology.IsBounded Q.V)
    (hx : Causal S X) (hd : Distinct X) (hp : Q.pass S X) (hn : ¬ Q.enough S X ∅) :
    ∃ k, ∃ x : RowT (k+1), Q.legal S x ∧ Q.gain S x X ∧ Q.first S x X := by
  let L := Q.localList S X
  have hs : L ⊆ X := inter_subset_left.trans (Q.kept_sub S X)
  have hL := finite_list hb hf hx hd
  obtain ⟨p,hp,h₁,h₂⟩ := shortest hL (hp.localizes hv) hn
  let Y := L ∩ {q | q.2 ≤ p.2}
  have hy : p ∈ Y := ⟨hp,le_refl p.2⟩
  obtain ⟨k,x,he,ho⟩ := sorted (hL.subset inter_subset_left) ⟨p,hy⟩
    (hd.mono (inter_subset_left.trans hs))
  have hl : Q.legal S x := by
    have hi (i) : x i ∈ Y := he.subset ⟨i,rfl⟩
    exact ⟨fun i => (hi i).1.2,ho,fun i j h => winners_compatible (S := S) (hx.sub inter_subset_left)
      (hd.mono inter_subset_left) (hi i).1.1 (hi j).1.1
      (fun e => h (ho.injective (congrArg Prod.snd e)))⟩
  have ht : cutoff x = p.2 :=
    le_antisymm (he.subset (show x (Fin.last k) ∈ range x from ⟨_,rfl⟩)).2
      (hl.ends (he.symm.subset hy))
  refine ⟨k,x,hl,⟨he.symm ▸ h₁,fun h => h₂ (enough_mono ?_ h)⟩,?_⟩
  · rw [beforeLast,he,ht]
    exact fun _ h => ⟨h.1.1,h.2⟩
  · rw [first,ht,he]
    ext r
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩

theorem cert_pass (hv : Q.Valid) (hx : Causal S X) (hd : Distinct X)
    (hc : Q.cert S n X) : Q.pass S X := by
  induction n using Nat.strong_induction_on generalizing Q with
  | h n ih =>
    rw [cert] at hc
    rcases hc with h|⟨k,hk,x,hs,hl,hg,h⟩
    · exact enough_mono (empty_subset _) h
    · have ha := ih _ (show n-(k+1) < n by omega) (next_valid Q S x) h
      exact enough_mono ((first_iff hv hx hd hs hl).mpr ha).inside hg.1

theorem cert_mono (h : n ≤ m) (hc : Q.cert S n X) : Q.cert S m X := by
  induction n using Nat.strong_induction_on generalizing Q m with
  | h n ih =>
    rw [cert] at hc ⊢
    rcases hc with h'|⟨k,hk,x,hs,hl,hg,h'⟩
    · exact .inl h'
    · exact .inr ⟨k,by omega,x,hs,hl,hg,ih (n-(k+1)) (by omega) (Nat.sub_le_sub_right h _) h'⟩

theorem gain.earlier (hg : Q.gain S x X) (hp : Q.plain) {t : ℝ}
    (ht : Q.A ⊆ Saturation.earlier t) : cutoff x < t := by
  by_contra! he
  apply hg.2
  refine ⟨.inl hp,fun p hm ha => ?_⟩
  obtain ⟨q,hq,hq',hc⟩ := hg.1.2 p hm ha
  exact ⟨q,⟨hq,hq'.trans_lt ((show p.2 < t from ht ha).trans_le he)⟩,hq',hc⟩

end Task

end RsaFormal.ForceFront.Positive
