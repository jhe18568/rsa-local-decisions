import SoftShelteringPoissonRain.Saturation.Tangency

/-! # Arbitrarily small openings above the exact contact threshold -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

open SoftSheltering
namespace Disk
variable {g : ℝ} {b : Bool} {p q : Pose}

def margin (g : ℝ) := (g-critical)/8

def offset (g : ℝ) (b : Bool) : Point :=
  (if b then 1/2+2*margin g else -(1/2+2*margin g),4/5)

theorem margin_pos (hg : critical < g) : 0 < margin g :=
  div_pos (sub_pos.mpr hg) (by norm_num)

theorem subwindow (hg : g ∈ Ioc critical limit) (b : Bool) :
    win (offset g b) (margin g) ⊆ win (rival g b) r := by
  have h₁ := margin_pos hg.1
  have h₂ : 0 ≤ r - 2*margin g := by
    have := hg.2
    unfold limit at this
    unfold margin critical
    linarith
  have hd : euclid (offset g b) (rival g b) = r-2*margin g := by
    rw [← sq_eq_sq₀ (euclid_nn _ _) h₂,euclid_sq]
    cases b <;> simp only [offset,rival,margin,critical,Bool.false_eq_true,ite_false,ite_true] <;> ring
  rintro p ⟨ha,hp⟩
  refine ⟨ha,(euclid_tri _ (offset g b) _).trans ?_⟩
  change euclid _ _ ≤ margin g at hp
  linarith

theorem space_between (hg : critical < g)
    (hp : p ∈ win (offset g false) (margin g)) (hq : q ∈ win (offset g true) (margin g)) :
    1 ≤ euclid p.2 q.2 := by
  have h := margin_pos hg
  have he : euclid (offset g false) (offset g true) = 1+4*margin g := by
    rw [← sq_eq_sq₀ (euclid_nn _ _) (by positivity),euclid_sq]
    simp only [offset,Bool.false_eq_true,ite_false,ite_true]
    ring
  linarith only [h,he,(dist_windows hp hq).2]

theorem open_pair (hg : g ∈ Ioc critical limit) : 0 < (task g).J ∅ 2 := by
  let w (b : Bool) := win (offset g b) (margin g)
  have hm (b) : 0 < (four g).window.μ (w b) := by
    have hs : w b ⊆ (four g).F :=
      fun _ hp => .inr (mem_iUnion.mpr ⟨b,subwindow hg b hp⟩)
    rw [local_measure hs]
    exact win_pos _ (margin_pos hg.1)
  let B (i : Fin 2) := if i = 0 then w false else w true
  have hh : univ.pi B ⊆ (task g).witness ∅ 2 := by
    intro x hx
    have h₀ : x 0 ∈ w false := hx 0 trivial
    have h₁ : x 1 ∈ w true := hx 1 trivial
    exact two ⟨hg.1.le,hg.2⟩ (subwindow hg _ h₀) (subwindow hg _ h₁)
      (space_between hg.1 h₀ h₁)
  refine lt_of_lt_of_le ?_ (measure_mono (μ := iidArray (four g).window.μ 2) hh)
  rw [iidArray,Measure.pi_pi,Fin.prod_univ_two]
  exact ENNReal.mul_pos (hm false).ne' (hm true).ne'

/-- For every g strictly above the tangency threshold the two-person
witness mass is positive and neither terminal outcome is certain. -/
theorem opening_example (hg : g ∈ Ioc critical limit) :
    (task g).J ∅ 1 = 0 ∧ 0 < (task g).J ∅ 2 ∧ ∅ ∈ (task g).A ∧
      0 < (task g).terminal (four g).F ∧ (task g).terminal (four g).F < 1 := by
  have ha : ∅ ∈ (task g).A := ⟨live _,2,by decide,open_pair hg⟩
  exact ⟨no_single ⟨hg.1.le,hg.2⟩,open_pair hg,ha,
    ((task g).initial (four g).borel (task g).encloses_self).2.2.mp ha⟩

end Disk
end RsaFormal.ForceFront.Saturation
