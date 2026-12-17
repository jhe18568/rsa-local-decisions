import SoftShelteringPoissonRain.Fluctuation.Lattice.Erase

/-! # From a change of accepted marks to a descending path leaving the crop -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Grid

def changed (S : Scene) (X Y : Sky) (p : Atom) :=
  p ∈ winnersAt S X \ winnersAt S Y ∨ p ∈ winnersAt S Y \ winnersAt S X

def crop (z : Point) (d : ℝ) (n : ℕ) (X : Sky) := X ∩ space (patch z d n)

def disagree (S : Scene) (z : Point) (d : ℝ) (n : ℕ) (T : ℝ≥0∞) (X : Sky) :=
  ∃ p ∈ X, p.1 ∈ poses z d ∧ p ∈ active T ∧ changed S X (crop z d n X) p

def errorProb (S : Scene) (z : Point) (d : ℝ) (n : ℕ) (T : ℝ≥0∞) :=
  storm.real {ω | disagree S z d n T (raw ω)}

variable {S : Scene} {z : Point} {d : ℝ} {X Y : Sky} {m n k : ℕ} {p : Atom} {T : ℝ≥0∞}

theorem changed.survivor (h : changed S X Y p) : p ∈ winnersAt S X ∪ winnersAt S Y :=
  h.imp (fun h => h.1) (fun h => h.1)

theorem backward (hx : Causal S X) (hy : Causal S Y) (hp : p ∈ winnersAt S X)
    (hp' : p ∈ Y) (hn : p ∉ winnersAt S Y) :
    ∃ q, pred S p q ∧ q ∈ winnersAt S Y \ winnersAt S X := by
  have hh : ¬chosen S Y p := fun h => hn ⟨hp',h⟩
  rw [decision hy hp'] at hh
  push Not at hh
  obtain ⟨q,hq,hp',hw⟩ := hh
  exact ⟨q,hp',⟨hq,hw⟩,fun h => (decision hx hp.1).mp hp.2 _ h.1 hp' h.2⟩

theorem changed.earlier (hx : Causal S X) (hs : Y ⊆ X) (hp : p ∈ Y) (h : changed S X Y p) :
    ∃ q ∈ X, pred S p q ∧ changed S X Y q := by
  rcases h with h|h
  · obtain ⟨q,hh,he⟩ := backward hx (hx.sub hs) h.1 hp h.2
    exact ⟨q,hs he.1.1,hh,.inr he⟩
  · obtain ⟨q,hh,he⟩ := backward (hx.sub hs) hx h.1 (hs hp) h.2
    exact ⟨q,he.1.1,hh,.inl he⟩

theorem changed.escape (hd : 0 < d) (hr : enclosing S (d/2)) (hx : Causal S X)
    (hs : X ⊆ space plane) (z : Point) (n) : ∀ p ∈ X, changed S X (crop z d n X) p →
    Grid.escape z d (winnersAt S X ∪ winnersAt S (crop z d n X)) n p := by
  refine causal_induction hx fun p hp ih h => ?_
  by_cases hi : rad (loc z d p) ≤ n
  · have hp' : p ∈ crop z d n X := ⟨hp,(root_key hd z n _).mpr ⟨hs hp,hi⟩⟩
    obtain ⟨q,hq,hq',he⟩ := h.earlier hx inter_subset_left hp'
    exact escape_step h.survivor hq'.1 (collision_key hd hr z (sym _ hq'.2)) (ih q hq hq' he)
  · exact ⟨0,fun _ => p,⟨fun _ _ => h.survivor,by simp,by simp,fun _ h _ h' _ => by omega⟩,
      rfl,le_rfl,lt_of_not_ge hi⟩

theorem disagree.trail (hd : 0 < d) (hr : enclosing S (d/2)) (hx : Causal S X)
    (hs : X ⊆ space plane) (h : disagree S z d n T X) :
    ∃ m > n, ∃ x : Track, Trail z d (winnersAt S X ∪ winnersAt S (crop z d n X)) m x ∧
      loc z d (x 0) = 0 ∧ x 0 ∈ active T := by
  obtain ⟨p,hp,ha,ht,he⟩ := h
  obtain ⟨m,x,hw,hi,hu,hn⟩ := changed.escape hd hr hx hs z n p hp he
  have hh : p.1 ∈ cell z d 0 := by simpa [cell] using ha
  have hz := hi.trans ((key_eq hd _ _ _).mp hh).2
  exact ⟨m,hn.trans_le (hw.depth hz le_rfl),x,hw,hz,active_down ht hu⟩

theorem disagree_of_event (hs : X ⊆ space plane) {C} (hc : C ⊆ poses z d)
    (he : ¬ (eventAt S plane C T X ↔ eventAt S (patch z d n) C T X)) :
    disagree S z d n T X := by
  rw [eventAt,inter_eq_self_of_subset_left hs,eventAt] at he
  by_contra hn
  apply he
  constructor
  · rintro ⟨p,hp,hc',ht⟩
    exact ⟨p,by_contra fun h => hn ⟨p,hp.1,hc hc',ht,.inl ⟨hp,h⟩⟩,hc',ht⟩
  · rintro ⟨p,hp,hc',ht⟩
    exact ⟨p,by_contra fun h => hn ⟨p,hp.1.1,hc hc',ht,.inr ⟨hp,h⟩⟩,hc',ht⟩

end Grid

end RsaFormal.ForceFront.Fluctuation
