import SoftShelteringPoissonRain.Saturation.Independent

/-! # Chronological decisions by finite backward depth -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

variable {S : Scene} {X Y : Sky} {p q : Atom} {n m : ℕ}

def pred (S : Scene) (p q : Atom) := q.2 < p.2 ∧ S.collide p.1 q.1

def chain (S : Scene) (X : Sky) : ℕ → Atom → Prop
  | 0, _ => True
  | n+1, p => ∃ q ∈ X, pred S p q ∧ chain S X n q

def decideAt (S : Scene) (X : Sky) : ℕ → Atom → Prop
  | 0, _ => True
  | n+1, p => ¬ ∃ q ∈ X, pred S p q ∧ decideAt S X n q

/-- The value assigned off the event of finite backward depth is never
used to claim a decision. -/
def chosen (S : Scene) (X : Sky) (p : Atom) :=
  ∃ n, ¬ chain S X n p ∧ decideAt S X n p

def Causal (S : Scene) (X : Sky) := ∀ p ∈ X, ∃ n, ¬ chain S X n p

def winnersAt (S : Scene) (X : Sky) := {p ∈ X | chosen S X p}

theorem chain_mono (h : X ⊆ Y) (hc : chain S X n p) : chain S Y n p := by
  induction n generalizing p with
  | zero => trivial
  | succ n ih =>
    obtain ⟨q,hq,hp,hc⟩ := hc
    exact ⟨q,h hq,hp,ih hc⟩

theorem Causal.sub (hx : Causal S X) (h : Y ⊆ X) : Causal S Y := by
  intro p hp
  obtain ⟨n,hn⟩ := hx p (h hp)
  exact ⟨n,fun hc => hn (chain_mono h hc)⟩

theorem chain_shorter (h : m ≤ n) (hc : chain S X n p) : chain S X m p := by
  induction m generalizing n p with
  | zero => trivial
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨q,hq,hp,hc⟩ := hc
      exact ⟨q,hq,hp,ih (Nat.le_of_succ_le_succ h) hc⟩

theorem no_pred (h : ¬ chain S X (n+1) p) (hq : q ∈ X) (hp : pred S p q) :
    ¬ chain S X n q := fun hc => h ⟨q,hq,hp,hc⟩

theorem stable_decision (h : ¬ chain S X n p) (hl : n ≤ m) :
    decideAt S X n p ↔ decideAt S X m p := by
  induction n generalizing m p with
  | zero => exact (h trivial).elim
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [decideAt,decideAt]
      exact not_congr (exists_congr fun q => and_congr_right fun hq =>
        and_congr_right fun hp => ih (no_pred h hq hp) (Nat.le_of_succ_le_succ hl))

theorem chosen_iff (h : ¬ chain S X n p) : chosen S X p ↔ decideAt S X n p := by
  refine ⟨?_,fun hd => ⟨n,h,hd⟩⟩
  rintro ⟨m,hm,hd⟩
  exact (stable_decision h (le_max_left n m)).mpr
    ((stable_decision hm (le_max_right _ _)).mp hd)

/-- The original strict-past rule holds simultaneously at all input
marks whose backward chains are bounded. -/
theorem decision (h : Causal S X) (hp : p ∈ X) :
    chosen S X p ↔ ∀ q ∈ X, pred S p q → ¬ chosen S X q := by
  obtain ⟨n,hn⟩ := h p hp
  cases n with
  | zero => exact (hn trivial).elim
  | succ n =>
    rw [chosen_iff hn,decideAt]
    push Not
    exact forall_congr' fun q => forall_congr' fun hq => forall_congr' fun h =>
      not_congr (chosen_iff (no_pred hn hq h)).symm

theorem causal_induction (h : Causal S X) {P : Atom → Prop}
    (step : ∀ p ∈ X, (∀ q ∈ X, pred S p q → P q) → P p) : ∀ p ∈ X, P p := by
  intro p hp
  obtain ⟨n,hn⟩ := h p hp
  induction n generalizing p with
  | zero => exact (hn trivial).elim
  | succ n ih => exact step p hp (fun q hq h' => ih q hq (no_pred hn hq h'))

theorem unique_decisions (h : Causal S X) {a : Atom → Prop}
    (ha : ∀ p ∈ X, a p ↔ ∀ q ∈ X, pred S p q → ¬ a q) :
    ∀ p ∈ X, a p ↔ chosen S X p := by
  refine causal_induction h fun p hp ih => ?_
  rw [ha p hp,decision h hp]
  exact forall_congr' fun q => forall_congr' fun hq => forall_congr' fun h' => not_congr (ih q hq h')

theorem causal_row (S : Scene) (a : Rain) : Causal S (pts a) := by
  let B (i : Fin a.1) := Finset.univ.filter (fun j => (a.2 j).2 < (a.2 i).2)
  have hB (i j) : j ∈ B i ↔ (a.2 j).2 < (a.2 i).2 := by simp [B]
  rintro _ ⟨i,rfl⟩
  refine ⟨(B i).card+1,?_⟩
  induction i using (finite_time_order Prod.snd a.2).induction with
  | h i ih =>
    rintro ⟨_,⟨j,rfl⟩,h,hc⟩
    have hs : B j ⊂ B i := by
      refine (Finset.ssubset_iff_of_subset (fun k hk =>
        (hB _ _).mpr (((hB _ _).mp hk).trans h.1))).mpr ⟨j,(hB _ _).mpr h.1,?_⟩
      rw [hB]
      exact lt_irrefl _
    exact ih j h.1 (chain_shorter (Finset.card_lt_card hs) hc)

theorem row_decision (S : Scene) (a : Rain) (i : Fin a.1) :
    chosen S (pts a) (a.2 i) ↔ i ∈ winners S.window.C univ a.2 := by
  induction i using (finite_time_order Prod.snd a.2).induction with
  | h i ih =>
    rw [decision (causal_row S a) (show a.2 i ∈ pts a from ⟨i,rfl⟩),wins _ _ _ i]
    constructor
    · intro h
      exact ⟨trivial,fun j hj ht hc => h _ ⟨j,rfl⟩ ⟨ht,hc⟩ ((ih j ht).mpr hj)⟩
    · rintro ⟨_,h⟩ _ ⟨j,rfl⟩ hj hc
      exact h _ ((ih j hj.1).mp hc) hj.1 hj.2

theorem winnersAt_row (S : Scene) (a : Rain) : winnersAt S (pts a) = pts (S.rsa a) := by
  ext p
  rw [Scene.rsa,accepted,pts_subrow]
  exact ⟨by rintro ⟨⟨i,rfl⟩,h⟩; exact ⟨i,(row_decision S a i).mp h,rfl⟩,
    by rintro ⟨i,h,rfl⟩; exact ⟨⟨i,rfl⟩,(row_decision S a i).mpr h⟩⟩

theorem earlier_eq (h : Causal S X) (hy : Y ⊆ X) {t : ℝ}
    (hs : ∀ q ∈ X, q.2 < t → q ∈ Y) :
    ∀ p ∈ X, p.2 < t → (chosen S X p ↔ chosen S Y p) := by
  refine causal_induction h fun p hp ih ht => ?_
  rw [decision h hp,decision (h.sub hy) (hs p hp ht)]
  exact ⟨fun hh q hq h' hc => hh q (hy hq) h' ((ih q (hy hq) h' (h'.1.trans ht)).mpr hc),
    fun hh q hq h' hc => hh q (hs q hq (h'.1.trans ht)) h' ((ih q hq h' (h'.1.trans ht)).mp hc)⟩

end RsaFormal.ForceFront.Saturation
