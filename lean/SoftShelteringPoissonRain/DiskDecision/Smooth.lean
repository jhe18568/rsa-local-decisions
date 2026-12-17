import SoftShelteringPoissonRain.DiskDecision.Energy

/-! # Differentiating the positional tests in the interior of a triangle chart -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

open scoped Topology
variable {ι : Type} [Fintype ι] {x : Table ι} {i j : ι}

/-- Continuous first derivatives in both coordinates of every label. -/
theorem energy_deriv {f g : Table ι → Point} {F G : Table ι →L[ℝ] Point}
    (hf : HasFDerivAt f F x) (hg : HasFDerivAt g G x) (v : Table ι) :
    fderiv ℝ (fun y => energy (f y) (g y)) x v = dot (f x-g x) (F v-G v) := by
  have he := ((((hf.fst.fun_sub hg.fst).pow 2).fun_add
    ((hf.snd.fun_sub hg.snd).pow 2)).const_mul (1/2:ℝ))
  unfold energy
  rw [he.fderiv]
  simp [dot]; ring

def contactScore (e : ι × ι) (x : Table ι) := energy (x e.1) (x e.2)

theorem contact_smooth (e : ι × ι) : ContDiff ℝ 1 (contactScore e) := by
  unfold contactScore energy
  fun_prop

theorem contact_grad (x : Table ι) (hn : i ≠ j) :
    grad (contactScore (i,j)) x = edge x (i,j) := by
  apply grad_eq
  intro v
  rw [work_edge x v hn]
  exact energy_deriv (hasFDerivAt_apply i x) (hasFDerivAt_apply j x) v

abbrev Face (ι : Type) := Fin 3 → ι

def area2 (l : Face ι) (x : Table ι) := orient (x (l 0)) (x (l 1)) (x (l 2))

def pole (l : Face ι) (x : Table ι) := circum (x (l 0)) (x (l 1)) (x (l 2))

def radiusScore (l : Face ι) (x : Table ι) := energy (x (l 0)) (pole l x)

def heightScore (l : Face ι) (x : Table ι) := altitude (pole l x) (x (l 0)) (x (l 1))

def groundScore (l : Face ι) (x : Table ι) := energy (pole l x) 0

variable {l : Face ι}

theorem area2_smooth (l : Face ι) : ContDiff ℝ 1 (area2 l) := by
  unfold area2 orient det
  fun_prop

theorem pole_smooth (h : area2 l x ≠ 0) : ContDiffAt ℝ 1 (pole l) x := by
  change orient _ _ _ ≠ 0 at h
  unfold pole circum energy turn
  unfold orient det at *
  fun_prop (disch := assumption)

theorem radius_smooth (h : area2 l x ≠ 0) : ContDiffAt ℝ 1 (radiusScore l) x := by
  have hp := pole_smooth h
  unfold radiusScore energy
  generalize pole l = f at hp ⊢
  fun_prop

theorem height_smooth (h : area2 l x ≠ 0) : ContDiffAt ℝ 1 (heightScore l) x := by
  have hp := pole_smooth h
  unfold heightScore altitude det
  generalize pole l = f at hp ⊢
  fun_prop

theorem ground_smooth (h : area2 l x ≠ 0) : ContDiffAt ℝ 1 (groundScore l) x := by
  have hp := pole_smooth h
  unfold groundScore energy
  generalize pole l = f at hp ⊢
  fun_prop

omit [Fintype ι] in
theorem radius_any (h : area2 l x ≠ 0) (i : Fin 3) :
    radiusScore l x = energy (x (l i)) (pole l x) := by
  have he := circum_radii (a := x (l 0)) (b := x (l 1)) (c := x (l 2)) h
  rw [radiusScore,energy_sym,energy_sym (x (l i)),energy_sq,energy_sq,pole]
  fin_cases i
  · rfl
  · rw [he.1]; rfl
  · rw [he.2]; rfl

theorem radius_direction (h : area2 l x ≠ 0) (i : Fin 3) (v : Table ι) :
    fderiv ℝ (radiusScore l) x v =
      dot (x (l i)-pole l x) (v (l i)-fderiv ℝ (pole l) x v) := by
  have he : radiusScore l =ᶠ[𝓝 x] (fun y => energy (y (l i)) (pole l y)) := by
    filter_upwards [((area2_smooth l).continuous.continuousAt (x := x)).eventually_ne h]
      with y hy
    exact radius_any hy i
  rw [he.fderiv_eq]
  exact energy_deriv (hasFDerivAt_apply _ x) ((pole_smooth h).differentiableAt one_ne_zero).hasFDerivAt _

end RsaFormal.ForceFront.DiskDecision
