import SoftShelteringPoissonRain.DiskDecision.Smooth

/-! # Circumradius differential from the three equality constraints -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {ι : Type} {x : Table ι} {p : Point} {r : ℝ} {l : Face ι} {w : Weights}

theorem support_chart (h : Support p r (x ∘ l) w) :
    area2 l x ≠ 0 ∧ pole l x = p ∧ radiusScore l x = r^2/2 := by
  have h₀ : euclid p (x (l 0)) = euclid p (x (l 1)) :=
    (h.radial 0).trans (h.radial 1).symm
  have h₁ : euclid p (x (l 0)) = euclid p (x (l 2)) :=
    (h.radial 0).trans (h.radial 2).symm
  have ho := circle_orient (h.injective.ne (by decide : (0:Fin 3) ≠ 1))
    (h.injective.ne (by decide : (0:Fin 3) ≠ 2)) (h.injective.ne (by decide : (1:Fin 3) ≠ 2)) h₀ h₁
  have he : pole l x = p := circum_eq ho h₀ h₁
  refine ⟨ho,he,?_⟩
  rw [radiusScore,he,energy_sq,euclid_sym,show euclid p (x (l 0)) = r from h.radial 0]

theorem support_inj (h : Support p r (x ∘ l) w) : Function.Injective l :=
  fun _ _ he => h.injective (congrArg x he)

theorem flat_of_zero (h : Support p 1 (x ∘ l) w) (hh : heightScore l x = 0) :
    Flat x p (l 0) (l 1) (l 2) := by
  have hin := support_inj h
  rw [heightScore,(support_chart h).2.1,altitude] at hh
  exact ⟨hin.ne (by decide),hin.ne (by decide),hin.ne (by decide),h.radial _,h.radial _,
    unit_collinear (h.radial 0) (h.radial 1) (h.injective.ne (by decide)) hh⟩

variable [Fintype ι]

theorem radial_gradient (h : area2 l x ≠ 0) (hp : pole l x = p)
    {u : ι → ℝ} (hr : Radial x p u) (hu : ∀ i, u i ≠ 0 → i ∈ range l) :
    grad (radiusScore l) x = radiusRow x p u := by
  apply grad_eq
  intro v
  let d := fderiv ℝ (pole l) x v
  let D := fderiv ℝ (radiusScore l) x v
  have hh (i) : u i * D = u i * dot (x i-p) (v i-d) := by
    by_cases he : u i = 0
    · simp [he]
    obtain ⟨j,rfl⟩ := hu i he
    unfold D
    rw [radius_direction h j,hp]
  have hm := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hh i)
  simp only [dot_sub_right,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hr.mass,one_mul,
    hr.balance,sub_zero] at hm
  simpa only [work,radiusRow,dot_smul] using hm

theorem support_grad (h : Support p 1 (x ∘ l) w) :
    grad (radiusScore l) x = radiusRow x p (distribute l w) := by
  obtain ⟨ha,hp,_⟩ := support_chart h
  apply radial_gradient ha hp h.radial_force
  intro i hi
  by_contra hn
  exact hi (Finset.sum_eq_zero fun k hk => (hn ⟨k,(Finset.mem_filter.mp hk).2⟩).elim)

theorem flat_grad (h : Support p 1 (x ∘ l) w) (hh : heightScore l x = 0) :
    grad (radiusScore l) x = radiusRow x p (ends (l 0) (l 1)) := by
  obtain ⟨ha,hp,_⟩ := support_chart h
  apply radial_gradient ha hp (flat_of_zero h hh).radial
  intro i hi
  by_contra hn
  have he (j) : i ≠ l j := fun hh => hn ⟨j,hh.symm⟩
  simp [ends,he 0,he 1] at hi

end RsaFormal.ForceFront.DiskDecision
