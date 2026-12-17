import SoftShelteringPoissonRain.Saturation.Locality

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

/-- Three numbers used by a certificate. They may be exact quadrature
masses or rigorous lower bounds from spatial integration. -/
structure Report where
  i : ℝ
  g : ℝ
  l : ℝ

namespace Report

def width (q : Report) (e : ℝ) := 1 - q.l + e - (q.i + q.g - e)

def containsBoth (q : Report) (e terminal remainder : ℝ) :=
  terminal ∈ Icc (q.i+q.g-e) (1-q.l+e) ∧
  remainder ∈ Icc (q.g-e) (1-q.i-q.l+e)

theorem same_width (q : Report) (e : ℝ) :
    1-q.i-q.l+e - (q.g-e) = q.width e := by unfold width; ring

def Below (p q : Report) := p.i ≤ q.i ∧ p.g ≤ q.g ∧ p.l ≤ q.l

def loss (p q : Report) := (q.i-p.i) + (q.g-p.g) + (q.l-p.l)

theorem enlarge {p q : Report} {e a b : ℝ} (h : p.Below q) (hq : q.containsBoth e a b) :
    p.containsBoth e a b ∧ p.width e = q.width e + p.loss q := by
  obtain ⟨hi,hg,hl⟩ := h
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hq
  unfold containsBoth width loss
  exact ⟨⟨⟨by linarith,by linarith⟩,by constructor <;> linarith⟩,by ring⟩

end Report

namespace Zone
variable {S U : Scene} (Z : Zone S) {Ω : Set Pose} {t e : ℝ} {l : Cells}

def report (U : Scene) (l : Cells) : Report :=
  ⟨Qf U l (event Z.I),Qf U l (event Z.G),Qf U l (event Z.L)⟩

def qA (U : Scene) (l : Cells) := Qf U l (event Z.A)

theorem exact_width (U : Scene) (l : Cells) (e : ℝ) :
    (Z.report U l).width e = (1 - Midpoint.Z U.window l) + Z.qA U l + 2*e := by
  simp only [report,Report.width,qA]
  linarith only [Z.Q_total U l]

/-- The three conclusions kept together for use in the stopping test. -/
def bounds (Ω : Set Pose) (t : ℝ) (U : Scene) (l : Cells) (e : ℝ) :=
  (Z.report U l).containsBoth e (Z.terminal Ω) (Z.terminal Ω - Z.θ Ω t) ∧
  (Z.report U l).width e = (1 - Midpoint.Z U.window l) + Z.qA U l + 2*e ∧
  Z.qA U l ≤ Z.undecided Ω t + e

/-- Apply the one-sided estimate to the two unions I+G and I+L as
single events. Applying separate estimates would overpay spatial error. -/
theorem assemble (hΩ : MeasurableSet Ω) (he : Z.Encloses Ω) (ht : 0 ≤ t)
    (hle : ∀ f : Test, UnitTest f → LocalOn Ω Z.W f →
      Qf U l f - e ≤ now S Ω t f) : Z.bounds Ω t U l e := by
  obtain ⟨_,hg,hl,ha⟩ := Z.local_tests he
  obtain ⟨h₁,h₂⟩ := Z.local_combined he
  obtain ⟨h₃,h₄,h₅,h₆⟩ := Z.actual_bounds hΩ he ht
  have hs := (hle _ Z.units.1 h₁).trans h₃
  have hf := hle _ Z.units.2 h₂
  rw [Z.Q_sure] at hs
  rw [Z.Q_fixed] at hf
  have hL := hle _ (event_unit Z.L_meas) hl
  have hG := hle _ (event_unit Z.G_meas) hg
  exact ⟨⟨⟨hs,by dsimp [report]; linarith only [h₄,hL]⟩,⟨hG.trans h₅,
    by dsimp [report]; linarith only [h₆,hf]⟩⟩,Z.exact_width _ _ _,
    sub_le_iff_le_add.mp (hle _ (event_unit Z.A_meas) ha)⟩

theorem finite_interval {ι : Type} [Fintype ι] (G : Tiling S ι)
    {R A : Finset ι} {r J D : ℕ} {v h : ℝ}
    (hw : Z.W ⊆ G.patch R) (hA : G.ball R r ⊆ A) (hv : 0 ≤ v)
    (hc : ∀ i, S.window.μ.real (G.cell i) ≤ v) (hJ : R.card ≤ J)
    (hd : ∀ i, (G.neighbors i).card ≤ D) (hl : Mesh h 0 S.T l) :
    Z.bounds S.F S.T (G.crop A) l (spatial J D r v S.T) := by
  apply Z.assemble S.borel Z.encloses_self S.pos.le
  intro f hf hr
  rw [original S hf.1]
  exact (G.local_cut hA hv hc hJ hd hf (hr.root Subset.rfl hw) hl).2.2.1

theorem full_interval {h : ℝ} (hl : Mesh h 0 S.T l) : Z.bounds S.F S.T S l 0 := by
  apply Z.assemble S.borel Z.encloses_self S.pos.le
  intro f hf _
  rw [original S hf.1,sub_zero]
  exact hf.underestimate_test S hl

end Zone
end RsaFormal.ForceFront.Saturation
