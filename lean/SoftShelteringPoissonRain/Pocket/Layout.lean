import SoftShelteringPoissonRain.Positive.Main
import FederTail6Disk

/-! # The twelve-dimensional parameter chart in the six-disk pocket construction -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

abbrev Box := Fin 6 → Point

def origin (a : Box) := a 0
def gap (a : Box) := (a 1).1
def offset (a : Box) : Fin 3 → ℝ := ![(a 1).2,(a 2).1,(a 2).2]
def outer (i : Fin 3) : Fin 6 := Fin.natAdd 3 i
def inner (i : Fin 3) : Fin 6 := Fin.castAdd 3 i

def direction (i : Fin 3) := 2*π*i/3
def middle (i : Fin 3) := direction i + π/3
def alpha (a : Box) (i : Fin 3) := direction i + offset a i
def guardAngle (a : Box) (i : Fin 3) := middle i + (a (outer i)).2
def guardRad (a : Box) (i : Fin 3) := 5/4 + (a (outer i)).1

def layout (a : Box) : Box :=
  Fin.append
    (fun i => orbit (origin a) (1+gap a) (alpha a i))
    (fun i => orbit (origin a) (guardRad a i) (guardAngle a i))

theorem xi (a : Box) (i) :
    layout a (inner i) = orbit (origin a) (1+gap a) (alpha a i) := Fin.append_left _ _ i

theorem yi (a : Box) (i) :
    layout a (outer i) = orbit (origin a) (guardRad a i) (guardAngle a i) := Fin.append_right _ _ i

theorem six (j : Fin 6) : (∃ i, j = inner i) ∨ (∃ i, j = outer i) := by
  by_cases h : j.val < 3
  · exact .inl ⟨⟨j.val,h⟩,rfl⟩
  · exact .inr ⟨⟨j.val-3,by omega⟩,Fin.ext (by simp [outer]; omega)⟩

theorem offset_cont (i) : Continuous (fun a => offset a i) := by
  fin_cases i <;> simp [offset] <;> fun_prop

theorem layout_cont : Continuous layout := by
  apply continuous_pi
  intro j
  rcases six j with ⟨i,rfl⟩|⟨i,rfl⟩
  · simp only [xi,alpha,orbit,origin,gap]
    have := offset_cont i
    fun_prop
  · simp only [yi,guardRad,guardAngle,origin,orbit]
    fun_prop

structure Valid (a : Box) : Prop where
  small : gap a ∈ Ioo 0 (1/48)
  tilt : ∀ i, |offset a i| ≤ 1/100
  radius : ∀ i, |(a (outer i)).1| ≤ 1/100
  angle : ∀ i, |(a (outer i)).2| ≤ 1/100

variable {a : Box}

theorem Valid.inner_band (h : Valid a) : 1 ≤ 1+gap a ∧ 1+gap a ≤ 49/48 :=
  ⟨by linarith [h.small.1],by linarith [h.small.2]⟩

theorem Valid.outer_band (h : Valid a) (i) :
    31/25 ≤ guardRad a i ∧ guardRad a i ≤ 63/50 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h.radius i)
  unfold guardRad
  constructor <;> linarith

theorem Valid.radii (h : Valid a) (j) :
    1+gap a ≤ euclid (layout a j) (origin a) ∧ euclid (layout a j) (origin a) ≤ 4/3 := by
  rcases six j with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [xi,orbit_dist _ (by linarith [h.inner_band.1] : 0 ≤ 1+gap a)]
    exact ⟨le_rfl,by linarith [h.inner_band.2]⟩
  · obtain ⟨h₁,h₂⟩ := h.outer_band i
    rw [yi,orbit_dist _ (by linarith : 0 ≤ guardRad a i)]
    constructor <;> linarith [h.inner_band.2]

end RsaFormal.ForceFront.Pocket
