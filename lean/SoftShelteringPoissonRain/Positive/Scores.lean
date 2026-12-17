import SoftShelteringPoissonRain.Positive.Thin

/-! # Only undecided prefixes require two residual positive sums -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

/-- Parameters for the finite prefix evaluation. The integration outside
the random surviving domain is still zero. -/
structure Panel where
  S : Scene
  Ω : Set Pose
  C : Set Pose
  z : Point
  r : ℝ
  d : ℝ
  ok : Setup S Ω C z r d

namespace Panel

variable (P : Panel) (n : ℕ) (Y : Set Pose)

def I := reached P.C Y
def L := ¬ P.I Y ∧ liveMass P.S P.C Y = 0
def G := ¬ P.I Y ∧ 0 < liveMass P.S P.C Y ∧ ¬ danger P.S P.Ω P.C Y
def A := ¬ P.I Y ∧ 0 < liveMass P.S P.C Y ∧ danger P.S P.Ω P.C Y

def credit := if P.I Y then (1:ℝ) else 0

def success := plus P.S (leftOver P.S P.Ω Y) (leftOver P.S P.C Y) ⊤ P.z P.r P.d n

def failure := minus P.S (leftOver P.S P.Ω Y) (leftOver P.S P.C Y) ⊤ P.z P.r P.d n

def earn := if P.G Y then 1 else if P.A Y then P.success n Y else 0

def lose := if P.L Y then 1 else if P.A Y then P.failure n Y else 0

def unresolved := if P.A Y then 1 - P.success n Y - P.failure n Y else 0

def topHit := P.credit Y + P.earn n Y

def other := P.credit Y + P.lose n Y

def exact := fullChance P.S P.Ω P.C Y

theorem partition : P.topHit n Y + P.lose n Y + P.unresolved n Y = 1 := by
  unfold topHit credit earn lose unresolved G L A
  by_cases h : P.I Y
  · simp [h]
  rcases eq_zero_or_pos (liveMass P.S P.C Y) with h₀|h₀
  · simp [h,h₀]
  · by_cases ht : danger P.S P.Ω P.C Y <;> simp [h,h₀,h₀.ne',ht]

theorem ok_score : P.topHit n Y ≤ P.exact Y ∧ P.lose n Y ≤ 1 - P.exact Y ∧
    P.credit Y ∈ Icc (0:ℝ) 1 ∧ 0 ≤ P.earn n Y ∧ 0 ≤ P.lose n Y ∧ 0 ≤ P.unresolved n Y := by
  have hv := support P.ok Y
  have hp := bracket (P.ok.restrict Y) ⊤
  have he := (hp.1 n)
  change opportunity P.S P.Ω P.C Y ∈ Icc (P.success n Y) (1 - P.failure n Y) at he
  have hs : 0 ≤ P.success n Y := ENNReal.toReal_nonneg
  have hf : 0 ≤ P.failure n Y := ENNReal.toReal_nonneg
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  unfold topHit credit earn lose unresolved G L A exact fullChance
  by_cases h : P.I Y
  · simp [h,show reached P.C Y from h]
  have h' : ¬ reached P.C Y := h
  rcases eq_zero_or_pos (liveMass P.S P.C Y) with h₀|h₀
  · simp [h,h',h₀,hv.1.mpr h₀]
  by_cases ht : danger P.S P.Ω P.C Y
  · simp only [h,h',h₀,h₀.ne',ht,not_true_eq_false,not_false_eq_true,and_true,and_false,
      ite_false,ite_true,zero_add]
    exact ⟨he.1,by linarith [he.2],h0,hs,hf,by linarith [he.1,he.2]⟩
  · simp [h,h',h₀,h₀.ne',ht,hv.2.1.mpr ⟨h₀,ht⟩]

theorem ranges :
    P.credit Y ∈ Icc (0:ℝ) 1 ∧ P.earn n Y ∈ Icc (0:ℝ) 1 ∧ P.lose n Y ∈ Icc (0:ℝ) 1 ∧
    P.unresolved n Y ∈ Icc (0:ℝ) 1 ∧ P.topHit n Y ∈ Icc (0:ℝ) 1 ∧ P.other n Y ∈ Icc (0:ℝ) 1 := by
  obtain ⟨_,_,hc,he,hl,hu⟩ := P.ok_score n Y
  have h := P.partition n Y
  unfold topHit at h ⊢
  unfold other
  refine ⟨hc,⟨he,?_⟩,⟨hl,?_⟩,⟨hu,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [hc.1,he,hl,hu,h]

theorem shrinks (P : Panel) (Y : Set Pose) :
    Tendsto (fun n => P.unresolved n Y) atTop (nhds 0) := by
  by_cases h : P.A Y
  · simp only [unresolved,h,ite_true]
    exact (bracket (P.ok.restrict Y) ⊤).2.2
  · simp only [unresolved,h,ite_false]; exact tendsto_const_nhds

end Panel

end RsaFormal.ForceFront.Positive
