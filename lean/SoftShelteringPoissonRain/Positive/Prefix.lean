import SoftShelteringPoissonRain.Positive.Query

/-! # Pathwise characterization of the exact local chronological prefix -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

variable {S : Scene} {X Y : Sky} {t : ℝ}

/-- An independent subconfiguration dominating every omitted proposal
by an earlier conflict must give the chronological decisions up to t. -/
theorem identifies (hx : Causal S X)
    (hy : Y ⊆ X)
    (hi : ∀ p ∈ Y, ∀ q ∈ Y, pred S p q → False)
    (hc : ∀ p ∈ X, p.2 ≤ t → p ∉ Y → ∃ q ∈ Y, pred S p q) :
    ∀ p ∈ X, p.2 ≤ t → (chosen S X p ↔ p ∈ Y) := by
  refine causal_induction hx fun p hp ih ht => ?_
  rw [decision hx hp]
  constructor
  · intro h
    by_contra hn
    obtain ⟨q,hq,he⟩ := hc p hp ht hn
    exact h q (hy hq) he ((ih q (hy hq) he (he.1.le.trans ht)).mpr hq)
  · exact fun h q hq he hh => hi p h q ((ih q hq he (he.1.le.trans ht)).mp hh) he

namespace Task
variable {Q : Task} {k : ℕ} {x : RowT (k+1)}

theorem kept_sub (Q : Task) (S : Scene) (X : Sky) : Q.kept S X ⊆ X :=
  fun _ hp => hp.1.1

theorem next_sub (Q : Task) (S : Scene) (x : RowT (k+1)) :
    X ∩ space (Q.next S x).D ⊆ X ∩ space Q.D := fun _ hp => ⟨hp.1,hp.2.1⟩

theorem first.inside (hf : Q.first S x X) : range x ⊆ Q.kept S X :=
  hf.symm.subset.trans inter_subset_left

theorem first.layer_kept (hf : Q.first S x X) (hx : Causal S X) (hd : Distinct X)
    {p} (hp : p ∈ Q.kept S X) (hl : p.1 ∈ Q.layer S x) (ht : p.2 ≤ cutoff x) :
    p ∈ range x := by
  rcases hl with hv|⟨_,i,hi⟩
  · exact hf.subset ⟨hp,hv,ht⟩
  by_cases he : p = x i
  · exact ⟨_,he.symm⟩
  · exact (winners_compatible (hx.sub inter_subset_left) (hd.mono inter_subset_left)
      hp (hf.inside ⟨i,rfl⟩) he hi).elim

theorem first.outside (hf : Q.first S x X) (hx : Causal S X) (hd : Distinct X) :
    ∀ p ∈ X ∩ space (Q.next S x).D, p.2 ≤ cutoff x →
      (chosen S (X ∩ space Q.D) p ↔ chosen S (X ∩ space (Q.next S x).D) p) := by
  have h₁ := hx.sub (show X ∩ space Q.D ⊆ X from inter_subset_left)
  have h₂ := h₁.sub (Q.next_sub S x)
  refine causal_induction h₂ fun p hp ih ht => ?_
  rw [decision h₁ (Q.next_sub S x hp),decision h₂ hp]
  constructor
  · exact fun h q hq he ha => h q (Q.next_sub S x hq) he
      ((ih q hq he (he.1.le.trans ht)).mpr ha)
  · intro h q hq he ha
    by_cases hl : q.1 ∈ Q.layer S x
    · exact Q.next_avoids S x hp.2 (hf.layer_kept hx hd ⟨hq,ha⟩ hl (he.1.le.trans ht)) he.2
    · have hq' : q ∈ X ∩ space (Q.next S x).D := ⟨hq.1,hq.2,hl⟩
      exact h q hq' he ((ih q hq' he (he.1.le.trans ht)).mp ha)

theorem first.requires (hf : Q.first S x X) (hv : Q.Valid) (hx : Causal S X) (hd : Distinct X) :
    (Q.next S x).pass S X := by
  refine ⟨.inl trivial,fun p hp ha => ?_⟩
  obtain ⟨hl,ht,hn⟩ := ha
  have hi : p ∈ X ∩ space Q.D := ⟨hp,layer_sub hv S x hl⟩
  have h : ¬ chosen S (X ∩ space Q.D) p := fun hc =>
    hn ⟨p,hf.layer_kept hx hd ⟨hi,hc⟩ hl ht.le,le_rfl,self_hit _ _⟩
  rw [decision (hx.sub inter_subset_left) hi] at h
  push Not at h
  obtain ⟨q,hq,he,hc⟩ := h
  have ht' := he.1.le.trans ht.le
  have hq' : q ∈ X ∩ space (Q.next S x).D :=
    ⟨hq.1,hq.2,fun hl' => hn ⟨q,hf.layer_kept hx hd ⟨hq,hc⟩ hl' ht',he.1.le,he.2⟩⟩
  exact ⟨q,⟨hq',(hf.outside hx hd q hq' ht').mp hc⟩,he.1.le,he.2⟩

theorem next_independent (hl : Q.legal S x) (hx : Causal S X) :
    ∀ p ∈ range x ∪ (Q.next S x).kept S X, ∀ q ∈ range x ∪ (Q.next S x).kept S X,
      pred S p q → False := by
  rintro p (hp|hp) q (hq|hq) he
  · exact hl.no_hit hp hq (fun e => he.1.ne (congrArg Prod.snd e.symm)) he.2
  · exact Q.next_avoids S x hq.1.2 hp (sym S he.2)
  · exact Q.next_avoids S x hp.1.2 hq he.2
  · exact (decision (hx.sub inter_subset_left) hp.1).mp hp.2 _ hq.1 he hq.2

theorem next_dominates (hx : Causal S X) (hd : Distinct X)
    (hs : range x ⊆ X) (ha : (Q.next S x).pass S X) :
    ∀ p ∈ X ∩ space Q.D, p.2 ≤ cutoff x → p ∉ range x ∪ (Q.next S x).kept S X →
      ∃ q ∈ range x ∪ (Q.next S x).kept S X, pred S p q := by
  intro p hp ht hn
  by_cases h : p.1 ∈ Q.layer S x
  · have ht' : p.2 < cutoff x := lt_of_le_of_ne ht fun he =>
      hn (.inl ⟨Fin.last k,hd (hs ⟨_,rfl⟩) hp.1 he.symm⟩)
    apply stops_pred hd (union_subset hs ((Q.next S x).kept_sub S X)) hp.1 hn
    by_cases hc : stops S (range x) p
    · exact stops_mono subset_union_left hc
    · exact stops_mono subset_union_right (ha.2 p hp.1 ⟨h,ht',hc⟩)
  · have hp' : p ∈ X ∩ space (Q.next S x).D := ⟨hp.1,hp.2,h⟩
    have hh : ¬ chosen S (X ∩ space (Q.next S x).D) p := fun hc => hn (.inr ⟨hp',hc⟩)
    rw [decision (hx.sub inter_subset_left) hp'] at hh
    push Not at hh
    obtain ⟨q,hq,he,hc⟩ := hh
    exact ⟨q,.inr ⟨hq,hc⟩,he⟩

/-- All early rejections, both in V and outside it, are accounted for
by precisely the next query. No condition is imposed on later successors. -/
theorem first_iff (hv : Q.Valid) (hx : Causal S X) (hd : Distinct X) (hs : range x ⊆ X)
    (hl : Q.legal S x) : Q.first S x X ↔ (Q.next S x).pass S X := by
  refine ⟨fun hf => hf.requires hv hx hd,fun ha => ?_⟩
  have he := identifies (hx.sub (show X ∩ space Q.D ⊆ X from inter_subset_left))
    (union_subset (subset_inter hs (hl.in_D hv)) (fun _ h => Q.next_sub S x h.1))
    (next_independent hl hx) (next_dominates hx hd hs ha)
  ext p
  constructor
  · rintro ⟨⟨hp,hc⟩,hv',ht⟩
    exact ((he p hp ht).mp hc).resolve_right fun h => h.1.2.2 (.inl hv')
  · intro hp
    have h : p ∈ X ∩ space Q.D := ⟨hs hp,hl.in_D hv hp⟩
    exact ⟨⟨h,(he p h (hl.ends hp)).mpr (.inl hp)⟩,hl.in_V hp,hl.ends hp⟩

end Task

end RsaFormal.ForceFront.Positive
