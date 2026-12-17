import SoftShelteringPoissonRain.DiskDecision.Uniform

/-! # Concrete radius, ground, height and coalescence measurements on arbitrary prefix sizes -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

abbrev Pair := Option Unit
abbrev Three := Option Pair
abbrev Four := Option Three

def extraPrice {α : Type} [Fintype α] (w : Option α → ℝ) :=
  costs (fun i => w (some i)) * ENNReal.ofReal (√(w none))

variable {α : Type} {n : ℕ}

def request (K : ℝ → Set (Table (Fin n))) (f : α → Table (Fin n) → ℝ)
    (c w : α → ℝ) :=
  {x | ∀ r : ℝ, x ∈ configs r → Spaced x → x ∈ slice (K r) f c w}

variable [Fintype α] {K : ℝ → Set (Table (Fin n))} {f : α → Table (Fin n) → ℝ}
  {c : α → ℝ} {R : ℝ} {y : Fin n}

theorem price_request (h : Criterion (K (R+4)) f c standard) (y : Fin n) :
    Estimate R y (request K f c) costs := by
  obtain ⟨ε,hε,C,hC,hb⟩ := h.local_bound R
  exact ⟨ε,hε,C,hC,fun w hw => (hb w (fun i => (hw i).2) y).mono
    (fun _ hx hh hs => hx _ hh hs) le_rfl⟩

theorem price_extra {g : Table (Fin n) → ℝ} (h : WithExtra (K (R+4)) f c g) (y : Fin n) :
    Estimate R y (request K (prepend g f) (prepend 0 c)) extraPrice := by
  obtain ⟨ε,hε,C,hC,hb⟩ := h.local_bound R
  refine ⟨ε,hε,C,hC,fun w hw => ?_⟩
  have he := hb (fun i => w (some i)) (fun i => (hw (some i)).2) _ (hw none) y
  have h' : prepend (w none) (fun i => w (some i)) = w := by funext i; cases i <;> rfl
  rw [h',mul_assoc] at he
  exact he.mono (fun _ hx hh hs => hx _ hh hs) le_rfl

theorem price_late (h : Criterion (K (R+4)) f c (specific y)) (h' : Criterion (K (R+4)) f c bonus) :
    Estimate R y (request K f c) costs := by
  obtain ⟨ε,hε,C,hC,hb⟩ := local_late h h' R
  exact ⟨ε,hε,C,hC,fun w hw => (hb w (fun i => (hw i).2)).mono
    (fun _ hx hh hs => hx _ hh hs) le_rfl⟩

def onePeak (w : Unit → ℝ) : Query := fun _ _ =>
  ⋃ l, request (fun r => locus r l univ) (oneRow (radiusScore l)) (oneRow (1/2)) w

def nearGround (w : Pair → ℝ) : Query := fun _ _ =>
  ⋃ l, request (fun r => locus r l univ) (prepend (groundScore l) (oneRow (radiusScore l)))
    (prepend (1/8) (oneRow (1/2))) w

def nearlyFlat (w : Pair → ℝ) : Query := fun _ _ =>
  ⋃ l, request (fun r => locus r l univ) (prepend (heightScore l) (oneRow (radiusScore l)))
    (prepend 0 (oneRow (1/2))) w

def flatCross (w : Three → ℝ) : Query := fun _ _ =>
  ⋃ l, request (fun r => locus r l univ)
    (prepend (groundScore l) (prepend (heightScore l) (oneRow (radiusScore l))))
    (prepend (1/8) (prepend 0 (oneRow (1/2)))) w

def twoPeaks (δ : ℝ) (w : Pair → ℝ) : Query := fun _ _ =>
  ⋃ l, ⋃ m, request (fun r => splitLocus r δ l m)
    (prepend (radiusScore m) (oneRow (radiusScore l))) (prepend (1/2) (oneRow (1/2))) w

def latePeak (w : Unit → ℝ) : Query := fun _ y =>
  ⋃ l, request (fun r => locus r l {y}) (oneRow (radiusScore l)) (oneRow (1/2)) w

abbrev Common (n : ℕ) := {q : Face (Fin n) × Face (Fin n) // Shared q.1 q.2}

def twoLoci (l m : Face (Fin n)) (r : ℝ) := locus r l univ ∩ locus r m univ

def closePair (w : Three → ℝ) : Query := fun n _ =>
  ⋃ i : Common n, request (twoLoci i.val.1 i.val.2)
    (prepend (heightScore i.val.1) (mergeTests i.val.1 i.val.2)) (prepend 0 mergeAim) w

def closeGround (w : Four → ℝ) : Query := fun n _ =>
  ⋃ i : Common n, request (twoLoci i.val.1 i.val.2)
    (prepend (heightScore i.val.1)
      (prepend (groundScore i.val.1) (mergeTests i.val.1 i.val.2)))
    (prepend 0 (prepend (1/8) mergeAim)) w

theorem one_ok : Estimable onePeak costs :=
  fun _ _ y => Estimate.iUnion fun l => price_request (single_test _ l) y

theorem near_ok : Estimable nearGround costs :=
  fun _ _ y => Estimate.iUnion fun l => price_request (single_ground _ l) y

theorem flat_ok : Estimable nearlyFlat costs :=
  fun _ _ y => Estimate.iUnion fun l => price_request (flat_test _ l) y

theorem crossing_ok : Estimable flatCross costs :=
  fun _ _ y => Estimate.iUnion fun l => price_request (flat_ground _ l) y

theorem two_ok {δ : ℝ} (hd : 0 < δ) : Estimable (twoPeaks δ) costs :=
  fun _ _ y => Estimate.iUnion fun l => Estimate.iUnion fun m =>
    price_request (separated_test _ hd l m) y

theorem late_ok : Estimable latePeak costs :=
  fun _ _ y => Estimate.iUnion fun l =>
    price_late (later_tests _ l y).1 (later_tests _ l y).2

theorem close_ok : Estimable closePair extraPrice :=
  fun _ _ y => Estimate.iUnion fun i => price_extra (shared_tests _ i.property) y

theorem close_ground_ok : Estimable closeGround extraPrice :=
  fun _ _ y => Estimate.iUnion fun i => price_extra (shared_ground _ i.property) y

end RsaFormal.ForceFront.DiskDecision
