import SoftShelteringPoissonRain.Positive.Prefix

/-! # Existence and uniqueness of the last label giving the first success -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

variable {S : Scene} {X Y : Sky} {k l : ℕ}

theorem sorted (hf : Y.Finite) (hn : Y.Nonempty) (hd : Distinct Y) :
    ∃ k, ∃ x : RowT (k+1), range x = Y ∧ StrictMono (Prod.snd ∘ x) := by
  let F := hf.image Prod.snd
  have h : 0 < F.toFinset.card := Finset.card_pos.mpr ⟨_,F.mem_toFinset.mpr
    (hn.image Prod.snd).choose_spec⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  let e := F.toFinset.orderEmbOfFin hk
  let x := fun i => Function.invFunOn Prod.snd Y (e i)
  have hi (i) : x i ∈ Y ∧ (x i).2 = e i :=
    Function.invFunOn_pos (F.mem_toFinset.mp (F.toFinset.orderEmbOfFin_mem hk i))
  refine ⟨k,x,Subset.antisymm (range_subset_iff.mpr fun i => (hi i).1) ?_,?_⟩
  · intro p hp
    have h : p.2 ∈ range e := by
      rw [show range e = _ from Finset.range_orderEmbOfFin _ hk,F.coe_toFinset]
      exact ⟨p,hp,rfl⟩
    obtain ⟨i,he⟩ := h
    exact ⟨i,hd (hi i).1 hp ((hi i).2.trans he)⟩
  · have eq : Prod.snd ∘ x = e := funext fun i => (hi i).2
    rw [eq]; exact e.strictMono

theorem same_order {x y : RowT k} (hx : StrictMono (Prod.snd ∘ x))
    (hy : StrictMono (Prod.snd ∘ y)) (he : range x = range y) (hd : Distinct (range x)) :
    x = y := by
  let F := finite_range (Prod.snd ∘ x)
  have hk : F.toFinset.card = k := by
    rw [← ncard_eq_toFinset_card _ F, ncard_range_of_injective hx.injective,Nat.card_fin]
  have hx' := Finset.orderEmbOfFin_unique hk (fun i => F.mem_toFinset.mpr ⟨i,rfl⟩) hx
  have hy' := Finset.orderEmbOfFin_unique hk (f := Prod.snd ∘ y) (fun i => F.mem_toFinset.mpr
    (by rw [Set.range_comp,he]; exact ⟨_,⟨i,rfl⟩,rfl⟩)) hy
  exact funext fun i => hd ⟨i,rfl⟩ (he.symm ▸ (show y i ∈ range y from ⟨i,rfl⟩))
    (congrFun (hx'.trans hy'.symm) i)

theorem latest (hf : Y.Finite) (hn : Y.Nonempty) :
    ∃ p ∈ Y, ∀ q ∈ Y, q.2 ≤ p.2 := by
  obtain ⟨p,hp,h⟩ := hf.toFinset.exists_max_image Prod.snd
    ⟨_,hf.mem_toFinset.mpr hn.choose_spec⟩
  exact ⟨p,hf.mem_toFinset.mp hp,fun q hq => h q (hf.mem_toFinset.mpr hq)⟩

namespace Task
variable {Q : Task} {x : RowT (k+1)} {y : RowT (l+1)}

theorem gain.not_empty (hg : Q.gain S x X) : ¬ Q.enough S X ∅ :=
  fun h => hg.2 (enough_mono (empty_subset _) h)

theorem first.before (hf : Q.first S x X) (hey : Q.first S y X)
    (ht : cutoff x < cutoff y) : range x ⊆ beforeLast y := by
  intro p hp
  have hh := hf.symm.subset hp
  exact ⟨hey.subset ⟨hh.1,hh.2.1,hh.2.2.trans ht.le⟩,hh.2.2.trans_lt ht⟩

theorem same_range (hx : Q.first S x X) (hy : Q.first S y X)
    (h₁ : Q.gain S x X) (h₂ : Q.gain S y X) : range x = range y := by
  have he : cutoff x = cutoff y := le_antisymm
    (le_of_not_gt (fun h => h₁.2 (enough_mono (hy.before hx h) h₂.1)))
    (le_of_not_gt (fun h => h₂.2 (enough_mono (hx.before hy h) h₁.1)))
  rw [← hx,← hy,he]

theorem same_length (hx : Q.legal S x) (hy : Q.legal S y)
    (he : range x = range y) : k = l := by
  have h := congrArg Set.ncard he
  rwa [ncard_range_of_injective hx.inj,ncard_range_of_injective hy.inj,
    Nat.card_fin,Nat.card_fin,Nat.succ.injEq] at h

theorem unique_first {y : RowT (k+1)} (hd : Distinct X) (hx : Q.legal S x)
    (hy : Q.legal S y) (fx : Q.first S x X) (fy : Q.first S y X) :
    x = y := by
  have h (a b : RowT (k+1)) (fa : Q.first S a X) (fb : Q.first S b X)
      (ht : cutoff a ≤ cutoff b) : range a ⊆ range b := by
    intro p hp
    have hh := fa.symm.subset hp
    exact fb.subset ⟨hh.1,hh.2.1,hh.2.2.trans ht⟩
  have he : (range x).ncard = (range y).ncard := by
    rw [ncard_range_of_injective hx.inj,ncard_range_of_injective hy.inj]
  apply same_order hx.2.1 hy.2.1 _ (hd.mono (fx.inside.trans (Q.kept_sub S X)))
  rcases le_total (cutoff x) (cutoff y) with ht|ht
  · exact Set.eq_of_subset_of_ncard_le (h _ _ fx fy ht) he.ge
  · exact (Set.eq_of_subset_of_ncard_le (h _ _ fy fx ht) he.le).symm

theorem shortest (hf : Y.Finite) (he : Q.enough S X Y) (hn : ¬ Q.enough S X ∅) :
    ∃ p ∈ Y, Q.enough S X (Y ∩ {q | q.2 ≤ p.2}) ∧ ¬ Q.enough S X (Y ∩ earlier p.2) := by
  let B := {p ∈ Y | Q.enough S X (Y ∩ {q | q.2 ≤ p.2})}
  have hb : B.Finite := hf.subset (fun _ h => h.1)
  obtain ⟨q,hq,hmax⟩ := latest hf (nonempty_iff_ne_empty.mpr (by rintro rfl; contradiction))
  have hq' : q ∈ B := ⟨hq,enough_mono (fun r hr => ⟨hr,hmax r hr⟩) he⟩
  obtain ⟨p,hp,hmin⟩ := hb.toFinset.exists_min_image Prod.snd ⟨q,hb.mem_toFinset.mpr hq'⟩
  have hp' := hb.mem_toFinset.mp hp
  refine ⟨p,hp'.1,hp'.2,fun h => ?_⟩
  have hn' : (Y ∩ earlier p.2).Nonempty := nonempty_iff_ne_empty.mpr fun e => hn (e ▸ h)
  obtain ⟨r,hr,hmax'⟩ := latest (hf.subset inter_subset_left) hn'
  have hr' : r ∈ B := ⟨hr.1,enough_mono (fun s hs => ⟨hs.1,hmax' s hs⟩) h⟩
  exact (hmin r (hb.mem_toFinset.mpr hr')).not_gt hr.2

end Task

end RsaFormal.ForceFront.Positive
