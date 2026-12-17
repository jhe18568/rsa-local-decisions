import SoftShelteringPoissonRain.Saturation.Causal
import SoftShelteringPoissonRain.Saturation.Joint

/-! # Finite local accepted configurations over the entire lifetime -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

variable {S : Scene} {X Y : Sky} {p q : Atom} {n m : ℕ}

open Filter
variable {Ω : Set Pose} {t s : ℝ}

def earlier (t : ℝ) : Sky := {q | q.2 < t}

theorem earlier_meas (t : ℝ) : MeasurableSet (earlier t) :=
  measurableSet_lt measurable_snd measurable_const

def past (t : ℝ) (X : Sky) := X ∩ earlier t

def RegularRain (S : Scene) (Ω : Set Pose) (X : Sky) :=
  Causal S X ∧ Distinct X ∧ X ⊆ Ω ×ˢ Ioi (0:ℝ)

theorem regular (S : Scene) (hΩ : MeasurableSet Ω) :
    ∀ᵐ ω ∂law Ω, RegularRain S Ω (raw ω) :=
  (causal S hΩ).and ((distinct Ω).and (raw_inside hΩ))

theorem regular_meas (S : Scene) (hΩ : MeasurableSet Ω) :
    MeasurableSet {ω | RegularRain S Ω (raw ω)} :=
  (causal_meas S).inter (distinct_meas.inter (support_meas (hΩ.prod measurableSet_Ioi)))

theorem RegularRain.sub (h : RegularRain S Ω X) (hy : Y ⊆ X) : RegularRain S Ω Y :=
  ⟨h.1.sub hy,h.2.1.mono hy,hy.trans h.2.2⟩

theorem winners_past (h : Causal S X) (t : ℝ) :
    winnersAt S (past t X) = winnersAt S X ∩ earlier t := by
  ext p
  have he := earlier_eq h (Y := past t X) inter_subset_left (t := t) (fun _ hp ht => ⟨hp,ht⟩)
  exact ⟨fun ⟨⟨hp,ht⟩,hc⟩ => ⟨⟨hp,(he p hp ht).mpr hc⟩,ht⟩,
    fun ⟨⟨hp,hc⟩,ht⟩ => ⟨⟨hp,ht⟩,(he p hp ht).mp hc⟩⟩

theorem winners_compatible (h : Causal S X) (hd : Distinct X)
    (hp : p ∈ winnersAt S X) (hq : q ∈ winnersAt S X) (hn : p ≠ q) :
    ¬ S.collide p.1 q.1 := by
  have ht : p.2 ≠ q.2 := fun he => hn (hd hp.1 hq.1 he)
  intro hc
  rcases lt_or_gt_of_ne ht with ht|ht
  · exact ((decision h hq.1).mp hq.2) _ hp.1 ⟨ht,sym S hc⟩ hp.2
  · exact ((decision h hp.1).mp hp.2) _ hq.1 ⟨ht,hc⟩ hq.2

/-- Only positions in the bounded observation scene are read. Decisions
still use all earlier proposals in X. -/
def held (S : Scene) (X : Sky) := {p ∈ S.F | ∃ t, (p,t) ∈ winnersAt S X}

theorem held_compatible (h : Causal S X) (hd : Distinct X)
    {x y : Pose} (hx : x ∈ held S X) (hy : y ∈ held S X) (hn : x ≠ y) :
    ¬ S.collide x y := by
  rcases hx with ⟨_,t,ht⟩
  rcases hy with ⟨_,s,hs⟩
  exact winners_compatible (p := (x,t)) (q := (y,s)) h hd ht hs
    (fun he => hn (congrArg Prod.fst he))

theorem held_finite (h : Causal S X) (hd : Distinct X) : (held S X).Finite := by
  obtain ⟨N,hN⟩ := S.packing
  by_contra hi
  obtain ⟨A,hA,he⟩ := Set.Infinite.exists_subset_card_eq hi (N+1)
  let e := (A.equivFinOfCardEq he).symm
  have hc : compatible S.window.C ⟨N+1,fun i => ((e i).val,0)⟩ :=
    fun i j hn => held_compatible h hd (hA (e i).2) (hA (e j).2)
      (fun he => hn (e.injective (Subtype.ext he)))
  exact Nat.not_succ_le_self N (hN _ hc (fun i => (hA (e i).2).1))

def seen (S : Scene) (X : Sky) : State :=
  if h : (held S X).Finite then h.toFinset else ∅

theorem seen_mem_finite (h : (held S X).Finite) {x : Pose} :
    x ∈ seen S X ↔ x ∈ held S X := by simp [seen,h]

theorem seen_mem (h : RegularRain S Ω X) {x : Pose} :
    x ∈ seen S X ↔ x ∈ S.F ∧ ∃ t, (x,t) ∈ winnersAt S X :=
  seen_mem_finite (held_finite h.1 h.2.1)

theorem seen_legal (h : RegularRain S Ω X) : Legal S (seen S X) :=
  ⟨fun _ hp => ((seen_mem h).mp hp).1,fun _ hp _ hq =>
    held_compatible h.1 h.2.1 ((seen_mem h).mp hp) ((seen_mem h).mp hq)⟩

theorem before_mem (h : RegularRain S Ω X) {x : Pose} :
    x ∈ seen S (past t X) ↔ x ∈ S.F ∧ ∃ s, (x,s) ∈ winnersAt S X ∧ s < t := by
  rw [seen_mem (h.sub (Y := past t X) inter_subset_left),winners_past h.1]
  rfl

theorem seen_mono (h : RegularRain S Ω X) (hle : s ≤ t) :
    seen S (past s X) ⊆ seen S (past t X) := by
  intro x hx
  obtain ⟨hp,u,hu,ht⟩ := (before_mem h).mp hx
  exact (before_mem h).mpr ⟨hp,u,hu,ht.trans_le hle⟩

theorem before_sub (h : RegularRain S Ω X) (t : ℝ) :
    seen S (past t X) ⊆ seen S X := by
  intro x hx
  obtain ⟨hp,u,hu,_⟩ := (before_mem h).mp hx
  exact (seen_mem h).mpr ⟨hp,u,hu⟩

/-- This random eventual bound is pathwise only. It is never used as an
independent-increments cut. -/
theorem stabilizes (h : RegularRain S Ω X) :
    ∀ᶠ t : ℝ in atTop, seen S (past t X) = seen S X := by
  have he : ∀ᶠ t : ℝ in atTop, ∀ x ∈ seen S X, x ∈ seen S (past t X) := by
    rw [eventually_all_finset]
    intro x hx
    obtain ⟨hp,u,hu⟩ := (seen_mem h).mp hx
    exact (eventually_gt_atTop u).mono fun t ht => (before_mem h).mpr ⟨hp,u,hu,ht⟩
  exact he.mono fun t ht => Finset.Subset.antisymm (before_sub h t) (fun x hx => ht x hx)

theorem Zone.hit_seen (Z : Zone S) (h : RegularRain S Ω X) :
    Z.hit (seen S X) ↔ struck S Z.C X := by
  constructor
  · rintro ⟨x,hx,hc⟩
    obtain ⟨_,t,ht⟩ := (seen_mem h).mp hx
    exact ⟨_,ht,hc⟩
  · rintro ⟨⟨x,t⟩,ht,hc⟩
    exact ⟨x,(seen_mem h).mpr ⟨Z.sub hc,t,ht⟩,hc⟩

end RsaFormal.ForceFront.Saturation
