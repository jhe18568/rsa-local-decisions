import SoftShelteringPoissonRain.Positive.Bracket

/-! # A deterministic spatial bound on the original rain read by every finite proof -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Task

/-- Only upper inclusions are needed for locality. The first hit query
and all the ordinary outer tests use this same predicate. -/
structure Radius (Q : Task) (S : Scene) (z : Point) (r d : ℝ) : Prop where
  reach : reachBound S d
  nn : 0 ≤ d
  test : Q.A ⊆ space (around z (r-d))
  window : Q.V ⊆ around z r
  outer : ∀ j, Q.outer j ⊆ around z (span r d (j+1))

def readRadius (r d : ℝ) (n : ℕ) := span (r-d) d n

variable {Q : Task} {S : Scene} {z : Point} {r d : ℝ} {X Y : Sky} {n k : ℕ}

theorem Radius.next (h : Radius Q S z r d) {x : RowT (k+1)} (hl : Q.legal S x) :
    Radius (Q.next S x) S z (r+2*d) d := by
  refine ⟨h.reach,h.nn,?_,?_,?_⟩
  · rintro p ⟨hp,_⟩
    change euclid p.1.2 z ≤ r+2*d-d
    rcases hp with h₁|⟨_,i,hc⟩
    · linarith [h.nn,show euclid p.1.2 z ≤ r from h.window h₁]
    · have hi : euclid (x i).1.2 z ≤ r := h.window (hl.1 i)
      linarith [(euclid_tri p.1.2 (x i).1.2 z).trans (add_le_add (h.reach hc) hi)]
  · refine inter_subset_right.trans ((h.outer 0).trans (around_mono ?_))
    simp [span]
  · intro j
    refine (h.outer (j+1)).trans (around_mono ?_)
    unfold span
    push_cast
    exact le_of_eq (by ring)

theorem Radius.transfer (h : Radius Q S z r d)
    (he : ∀ p ∈ space (around z (readRadius r d n)), p ∈ X → p ∈ Y)
    (ha : ∀ p ∈ space (around z (readRadius r d n)), p ∈ Y → p ∈ X)
    (hx : Q.cert S n X) : Q.cert S n Y := by
  induction n using Nat.strong_induction_on generalizing Q r with
  | h n ih =>
    have hb : Q.A ⊆ space (around z (readRadius r d n)) := by
      intro p hp
      apply around_mono (s := readRadius r d n) (r := r-d) _ (h.test hp)
      simpa [readRadius,span] using mul_nonneg (show (0:ℝ) ≤ 2*n by positivity) h.nn
    have hf : X ∩ Q.A = Y ∩ Q.A := Set.ext fun p =>
      ⟨fun h => ⟨he p (hb h.2) h.1,h.2⟩,fun h => ⟨ha p (hb h.2) h.1,h.2⟩⟩
    rw [cert] at hx ⊢
    rcases hx with hw|⟨k,hk,x,hs,hl,hg,hc⟩
    · exact .inl ((enough_dep hf).mp hw)
    have hr : r ≤ readRadius r d n := by
      have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      unfold readRadius span
      nlinarith [h.nn]
    have hs' : range x ⊆ Y :=
      fun p hp => he p (around_mono hr (h.window (hl.in_V hp))) (hs hp)
    have hl' : readRadius (r+2*d) d (n-(k+1)) ≤ readRadius r d n := by
      have hh := span_mono (r-d) h.nn (show n-(k+1)+1 ≤ n by omega)
      rw [span_succ] at hh
      unfold readRadius span at *
      linarith
    exact .inr ⟨k,hk,x,hs',hl,(gain_dep hf).mp hg,ih _ (show n-(k+1) < n by omega)
      (h.next hl) (fun p hp => he p (around_mono hl' hp))
        (fun p hp => ha p (around_mono hl' hp)) hc⟩

theorem Radius.reads (h : Radius Q S z r d) (n : ℕ) :
    ReadsPart (space (around z (readRadius r d n))) (Q.cert S n) :=
  fun _ => ⟨h.transfer (fun _ hp h => ⟨h,hp⟩) (fun _ _ h => h.1),
    h.transfer (fun _ _ h => h.1) (fun _ hp h => ⟨h,hp⟩)⟩

end Task

variable {S : Scene} {Ω C : Set Pose} {z : Point} {r d : ℝ}

theorem hit_radius (h : Setup S Ω C z r d) (t) :
    (hit Ω C t z r d).Radius S z r d :=
  ⟨h.reach,h.distance,empty_subset _,h.encloses,fun _ => Subset.rfl⟩

theorem miss_radius (h : Setup S Ω C z r d) (t) :
    (miss Ω C t z r d).Radius S z (r+d) d :=
  ⟨h.reach,h.distance,by rw [add_sub_cancel_right]; exact fun _ hp => h.encloses hp.1,
    inter_subset_right,fun _ => Subset.rfl⟩

theorem hit_reads (h : Setup S Ω C z r d) (t) (n : ℕ) :
    ReadsPart (space (around z (r + (2*n-1)*d))) ((hit Ω C t z r d).cert S n) := by
  rw [show r + (2*(n:ℝ)-1)*d = Task.readRadius r d n by unfold Task.readRadius span; ring]
  exact (hit_radius h t).reads n

theorem miss_reads (h : Setup S Ω C z r d) (t) (n : ℕ) :
    ReadsPart (space (around z (r + 2*n*d))) ((miss Ω C t z r d).cert S n) := by
  rw [show r + 2*(n:ℝ)*d = Task.readRadius (r+d) d n by unfold Task.readRadius span; ring]
  exact (miss_radius h t).reads n

end RsaFormal.ForceFront.Positive
