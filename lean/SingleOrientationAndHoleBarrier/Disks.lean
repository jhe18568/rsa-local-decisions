import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open Set

namespace RsaFormal

/-- Squared Euclidean distance on `ℝ × ℝ`. -/
def euclidDistSq2 (x y : ℝ × ℝ) : ℝ :=
  (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2

lemma euclidDistSq2_comm (p q : ℝ × ℝ) : euclidDistSq2 p q = euclidDistSq2 q p := by
  unfold euclidDistSq2; ring

/-- Closed Euclidean disk `{x ∈ ℝ² : ‖x - c‖₂ ≤ R}` of radius `R` centered at `c`. -/
def closedDisk (c : ℝ × ℝ) (R : ℝ) : Set (ℝ × ℝ) :=
  { x | euclidDistSq2 x c ≤ R ^ 2 }

/-- Open Euclidean disk `{x ∈ ℝ² : ‖x - c‖₂ < r}` of radius `r` centered at `c`. -/
def openDisk (c : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) :=
  { x | euclidDistSq2 x c < r ^ 2 }

/-- Closed Euclidean annulus `{x ∈ ℝ² : r ≤ ‖x - c‖₂ ≤ R}` with inner hole radius `r` and
outer radius `R`. -/
def closedAnnulus (c : ℝ × ℝ) (r R : ℝ) : Set (ℝ × ℝ) :=
  { x | r ^ 2 ≤ euclidDistSq2 x c ∧ euclidDistSq2 x c ≤ R ^ 2 }

/-- Open Euclidean annulus `{x ∈ ℝ² : r < ‖x - c‖₂ < R}` (the topological interior of
`closedAnnulus c r R` for `0 < r < R`). -/
def openAnnulus (c : ℝ × ℝ) (r R : ℝ) : Set (ℝ × ℝ) :=
  { x | r ^ 2 < euclidDistSq2 x c ∧ euclidDistSq2 x c < R ^ 2 }

end RsaFormal
