import SoftShelteringPoissonRain.Positive.Vacancy

/-! # Separate hit and miss expansions with deterministic readout windows -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

variable {S : Scene} {Ω C : Set Pose} {X : Sky} {z : Point} {r d : ℝ} {t : ℝ≥0∞}

structure Setup (S : Scene) (Ω C : Set Pose) (z : Point) (r d : ℝ) : Prop where
  domain : MeasurableSet Ω
  turns : Turns Ω
  target : MeasurableSet C
  subset : C ⊆ Ω
  encloses : C ⊆ around z r
  reach : reachBound S d
  radius : 0 ≤ r
  distance : 0 ≤ d

namespace Setup

theorem bounded (h : Setup S Ω C z r d) : Bornology.IsBounded C :=
  (around_bounded h.turns z r).subset (subset_inter h.subset h.encloses)

theorem negative (h : Setup S Ω C z r d) (t) :
    (miss Ω C t z r d).Sweep S Ω z (r+d) d 0 := by
  refine ⟨miss_valid _ _ _ _ _ _,miss_borel h.domain h.target _ _ _ _,h.reach,
    sdiff_subset,?_,?_,?_,fun _ he => he.elim,?_⟩
  · simp [miss,span]
  · exact fun _ hp => ⟨hp.1.1,hp.2⟩
  · intro p hp
    simpa only [span,Nat.cast_zero,mul_zero,zero_mul,add_zero] using
      add_le_add (show euclid p.1.2 z ≤ r from h.encloses hp.1) (le_refl d)
  · simp [miss]

theorem head (_h : Setup S Ω C z r d) (t) : (hit Ω C t z r d).Sees S :=
  ⟨fun _ hp _ => hp.1,fun _ hp => hp.elim⟩

theorem positive (h : Setup S Ω C z r d) {k} {x : RowT (k+1)}
    (hl : (hit Ω C t z r d).legal S x) :
    ((hit Ω C t z r d).next S x).Sweep S Ω z (r+2*d) d 0 := by
  let Q := hit Ω C t z r d
  have he : Q.outer 0 = around z (r + 2*d) := by simp [Q,hit,span]
  refine ⟨Q.next_valid S x,(hit_borel h.domain h.target _ _ _ _).next S x,
    h.reach,sdiff_subset,?_,?_,?_,fun _ hh => hh.elim,?_⟩
  · change _ ∩ Q.outer 0 = _
    rw [he]
    simp only [span,Nat.cast_zero,mul_zero,zero_mul,add_zero]
    rfl
  · intro p hp
    exact ⟨hp.1.1,he.subset hp.2⟩
  · rintro p ⟨hp,_⟩
    simp only [span,Nat.cast_zero,mul_zero,zero_mul,add_zero]
    rcases hp with h₁|⟨_,i,hc⟩
    · linarith [h.distance,show euclid p.1.2 z ≤ r from h.encloses h₁]
    · have hi : euclid (x i).1.2 z ≤ r := h.encloses (hl.1 i)
      linarith [(euclid_tri p.1.2 (x i).1.2 z).trans (add_le_add (h.reach hc) hi)]
  · intro i
    change around z (span r d (i+1+1)) = _
    congr 1
    unfold span
    push_cast
    ring

theorem hit_finite (h : Setup S Ω C z r d) (t) :
    ∀ᵐ ω ∂storm, eventAt S Ω C t (raw ω) ↔ ∃ n, (hit Ω C t z r d).cert S n (raw ω) := by
  have ha := Task.all_finite S z h.domain h.turns
    (show 0 ≤ r + 2*d from add_nonneg h.radius (mul_nonneg (by norm_num) h.distance)) h.distance
  let Q := hit Ω C t z r d
  have hv := hit_valid h.subset t z r d
  filter_upwards [ha,regular S MeasurableSet.univ] with ω hw hx
  rw [← hit_iff S Ω C t z r d]
  refine ⟨fun hp => ?_,fun ⟨n,hc⟩ => Task.cert_pass hv hx.1 hx.2.1 hc⟩
  have hn : ¬ Q.enough S (raw ω) ∅ := fun hs => (hs.1.resolve_left id).choose_spec.1.elim
  obtain ⟨k,x,hl,hg,hf⟩ := Task.extract (h.head t) h.target h.bounded hx.1 hx.2.1 hp hn
  obtain ⟨n,he⟩ := (hw _ (h.positive hl)).mp (hf.requires hv hx.1 hx.2.1)
  refine ⟨n+(k+1),?_⟩
  rw [Task.cert]
  exact .inr ⟨k,by omega,x,hf.inside.trans (Q.kept_sub S _),hl,hg,by simpa⟩

theorem miss_finite (h : Setup S Ω C z r d) (t) :
    ∀ᵐ ω ∂storm, ¬ eventAt S Ω C t (raw ω) ↔ ∃ n, (miss Ω C t z r d).cert S n (raw ω) := by
  have ha := Task.finite_certificate (h.negative t) h.domain h.turns
    (add_nonneg h.radius h.distance) h.distance
  filter_upwards [ha,regular S MeasurableSet.univ] with ω hw hx
  exact (miss_iff h.subset hx.1 hx.2.1 _ _ _ _).symm.trans hw

end Setup

end RsaFormal.ForceFront.Positive
