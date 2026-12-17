/-
Copyright (c) 2026 PHY4217 ZG01 RSA FYP.
-/

import SingleOrientationAndHoleBarrier
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section

open Set MeasureTheory Topology
open scoped Real ENNReal

namespace RsaFormal

/-- Orientation-preserving planar rigid motion `p ↦ R(θ) p + t` in `SE(2)` acting on `ℝ × ℝ`. -/
@[ext]
structure RigidMotion2D where
  θ : ℝ
  t : ℝ × ℝ

namespace RigidMotion2D

/-- Apply `g = (θ, t)` to `p = (p.1, p.2) ∈ ℝ × ℝ` via exact rotation matrix plus translation. -/
def apply (g : RigidMotion2D) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos g.θ * p.1 - Real.sin g.θ * p.2 + g.t.1,
   Real.sin g.θ * p.1 + Real.cos g.θ * p.2 + g.t.2)

/-- Identity rigid motion `(0, (0, 0))`. -/
def id : RigidMotion2D := ⟨0, (0, 0)⟩

/-- Pure translation by `v ∈ ℝ × ℝ`. -/
def ofTrans (v : ℝ × ℝ) : RigidMotion2D := ⟨0, v⟩

/-- Composition `g₁ ∘ g₂` of two rigid motions. -/
def comp (g₁ g₂ : RigidMotion2D) : RigidMotion2D :=
  ⟨g₁.θ + g₂.θ, g₁.apply g₂.t⟩

/-- Inverse rigid motion `g⁻¹`. -/
def inv (g : RigidMotion2D) : RigidMotion2D :=
  ⟨-g.θ, (-(Real.cos g.θ * g.t.1 + Real.sin g.θ * g.t.2),
          Real.sin g.θ * g.t.1 - Real.cos g.θ * g.t.2)⟩

@[simp]
theorem apply_id (p : ℝ × ℝ) : id.apply p = p := by
  ext <;> simp [apply, id]

@[simp]
theorem apply_ofTrans (v p : ℝ × ℝ) : (ofTrans v).apply p = p + v := by
  ext <;> simp [apply, ofTrans]

@[simp]
theorem apply_comp (g₁ g₂ : RigidMotion2D) (p : ℝ × ℝ) :
    (g₁.comp g₂).apply p = g₁.apply (g₂.apply p) := by
  ext <;> simp only [apply, comp, Real.cos_add, Real.sin_add] <;> ring

@[simp]
theorem apply_inv_apply (g : RigidMotion2D) (p : ℝ × ℝ) :
    g.inv.apply (g.apply p) = p := by
  have hsc : Real.sin g.θ ^ 2 + Real.cos g.θ ^ 2 = 1 := Real.sin_sq_add_cos_sq g.θ
  ext
  · simp only [apply, inv, Real.cos_neg, Real.sin_neg]
    calc Real.cos g.θ * (Real.cos g.θ * p.1 - Real.sin g.θ * p.2 + g.t.1) -
            -Real.sin g.θ * (Real.sin g.θ * p.1 + Real.cos g.θ * p.2 + g.t.2) +
          -(Real.cos g.θ * g.t.1 + Real.sin g.θ * g.t.2)
        = (Real.sin g.θ ^ 2 + Real.cos g.θ ^ 2) * p.1 := by ring
      _ = p.1 := by rw [hsc, one_mul]
  · simp only [apply, inv, Real.cos_neg, Real.sin_neg]
    calc -Real.sin g.θ * (Real.cos g.θ * p.1 - Real.sin g.θ * p.2 + g.t.1) +
            Real.cos g.θ * (Real.sin g.θ * p.1 + Real.cos g.θ * p.2 + g.t.2) +
          (Real.sin g.θ * g.t.1 - Real.cos g.θ * g.t.2)
        = (Real.sin g.θ ^ 2 + Real.cos g.θ ^ 2) * p.2 := by ring
      _ = p.2 := by rw [hsc, one_mul]

@[simp]
theorem apply_apply_inv (g : RigidMotion2D) (p : ℝ × ℝ) :
    g.apply (g.inv.apply p) = p := by
  have hsc : Real.sin g.θ ^ 2 + Real.cos g.θ ^ 2 = 1 := Real.sin_sq_add_cos_sq g.θ
  ext
  · simp only [apply, inv, Real.cos_neg, Real.sin_neg]
    calc Real.cos g.θ * (Real.cos g.θ * p.1 - -Real.sin g.θ * p.2 +
              -(Real.cos g.θ * g.t.1 + Real.sin g.θ * g.t.2)) -
            Real.sin g.θ * (-Real.sin g.θ * p.1 + Real.cos g.θ * p.2 +
              (Real.sin g.θ * g.t.1 - Real.cos g.θ * g.t.2)) + g.t.1
        = (Real.sin g.θ ^ 2 + Real.cos g.θ ^ 2) * p.1 +
            (1 - (Real.sin g.θ ^ 2 + Real.cos g.θ ^ 2)) * g.t.1 := by ring
      _ = p.1 := by rw [hsc]; ring
  · simp only [apply, inv, Real.cos_neg, Real.sin_neg]
    calc Real.sin g.θ * (Real.cos g.θ * p.1 - -Real.sin g.θ * p.2 +
              -(Real.cos g.θ * g.t.1 + Real.sin g.θ * g.t.2)) +
            Real.cos g.θ * (-Real.sin g.θ * p.1 + Real.cos g.θ * p.2 +
              (Real.sin g.θ * g.t.1 - Real.cos g.θ * g.t.2)) + g.t.2
        = (Real.sin g.θ ^ 2 + Real.cos g.θ ^ 2) * p.2 +
            (1 - (Real.sin g.θ ^ 2 + Real.cos g.θ ^ 2)) * g.t.2 := by ring
      _ = p.2 := by rw [hsc]; ring

theorem bijective (g : RigidMotion2D) : Function.Bijective g.apply :=
  Function.bijective_iff_has_inverse.mpr ⟨g.inv.apply, g.apply_inv_apply, g.apply_apply_inv⟩

theorem injective (g : RigidMotion2D) : Function.Injective g.apply :=
  g.bijective.1

theorem surjective (g : RigidMotion2D) : Function.Surjective g.apply :=
  g.bijective.2

/-- Exact Euclidean squared-distance preservation (`SE(2)` isometry on `ℝ²`). -/
theorem euclidDistSq2_apply (g : RigidMotion2D) (p q : ℝ × ℝ) :
    euclidDistSq2 (g.apply p) (g.apply q) = euclidDistSq2 p q := by
  have hsc : Real.sin g.θ ^ 2 + Real.cos g.θ ^ 2 = 1 := Real.sin_sq_add_cos_sq g.θ
  unfold euclidDistSq2 apply
  have h1 :
      (Real.cos g.θ * p.1 - Real.sin g.θ * p.2 + g.t.1 -
          (Real.cos g.θ * q.1 - Real.sin g.θ * q.2 + g.t.1)) ^ 2 +
        (Real.sin g.θ * p.1 + Real.cos g.θ * p.2 + g.t.2 -
          (Real.sin g.θ * q.1 + Real.cos g.θ * q.2 + g.t.2)) ^ 2 =
      (Real.sin g.θ ^ 2 + Real.cos g.θ ^ 2) * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
    ring
  rw [h1, hsc, one_mul]

/-- Pure translations are isometries for the product metric on `ℝ × ℝ`. -/
theorem isometry_ofTrans (v : ℝ × ℝ) : Isometry (ofTrans v).apply := by
  rw [isometry_iff_dist_eq]
  intro p q
  rw [apply_ofTrans, apply_ofTrans]
  exact dist_add_right p q v

theorem continuous_apply (g : RigidMotion2D) : Continuous g.apply := by
  unfold apply
  fun_prop

/-- Every planar rigid motion is a homeomorphism `(ℝ × ℝ) ≃ₜ (ℝ × ℝ)`. -/
def toHomeomorph (g : RigidMotion2D) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := g.apply
  invFun := g.inv.apply
  left_inv := g.apply_inv_apply
  right_inv := g.apply_apply_inv
  continuous_toFun := g.continuous_apply
  continuous_invFun := g.inv.continuous_apply

@[simp]
theorem toHomeomorph_apply (g : RigidMotion2D) (p : ℝ × ℝ) :
    g.toHomeomorph p = g.apply p := rfl

/-- Linear rotation operator `R(θ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)`. -/
def rotLinear (θ : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (Real.cos θ * p.1 - Real.sin θ * p.2, Real.sin θ * p.1 + Real.cos θ * p.2)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' c p := by ext <;> simp <;> ring

/-- Exact unit determinant `det R(θ) = cos²θ + sin²θ = 1`. -/
theorem det_rotLinear (θ : ℝ) : LinearMap.det (rotLinear θ) = 1 := by
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] ℝ × ℝ := LinearEquiv.finTwoArrow ℝ ℝ
  let f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := (e.symm : ℝ × ℝ →ₗ[ℝ] (Fin 2 → ℝ)).comp
    ((rotLinear θ).comp (e : (Fin 2 → ℝ) →ₗ[ℝ] ℝ × ℝ))
  have hconj : LinearMap.det f = LinearMap.det (rotLinear θ) :=
    LinearMap.det_conj (rotLinear θ) e.symm
  rw [← hconj, ← LinearMap.det_toMatrix', Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix' f 0 0 = Real.cos θ := by
    simp [f, e, rotLinear, LinearMap.toMatrix'_apply]
  have h01 : LinearMap.toMatrix' f 0 1 = -Real.sin θ := by
    simp [f, e, rotLinear, LinearMap.toMatrix'_apply]
  have h10 : LinearMap.toMatrix' f 1 0 = Real.sin θ := by
    simp [f, e, rotLinear, LinearMap.toMatrix'_apply]
  have h11 : LinearMap.toMatrix' f 1 1 = Real.cos θ := by
    simp [f, e, rotLinear, LinearMap.toMatrix'_apply]
  rw [h00, h01, h10, h11]
  have hsc := Real.sin_sq_add_cos_sq θ
  nlinarith

/-- Every `g : RigidMotion2D` preserves 2D Lebesgue `volume` on `ℝ × ℝ`. -/
theorem measurePreserving (g : RigidMotion2D) : MeasurePreserving g.apply volume volume := by
  have hrot_mp : MeasurePreserving (rotLinear g.θ) volume volume := by
    refine ⟨(rotLinear g.θ).continuous_of_finiteDimensional.measurable, ?_⟩
    have hdet : LinearMap.det (rotLinear g.θ) ≠ 0 := by rw [det_rotLinear]; exact one_ne_zero
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet, det_rotLinear]
    simp
  have htrans_mp : MeasurePreserving (fun p : ℝ × ℝ => p + g.t) volume volume :=
    measurePreserving_add_right volume g.t
  have hcomp : g.apply = (fun p : ℝ × ℝ => p + g.t) ∘ (rotLinear g.θ) := by
    funext p
    ext <;> simp [apply, rotLinear]
  rw [hcomp]
  exact htrans_mp.comp hrot_mp

/-- Lift a planar rigid motion to `VolPresHomeo2D` (for reuse with `HullClosed` theorems). -/
def toVolPresHomeo2D (g : RigidMotion2D) : VolPresHomeo2D where
  toHomeomorph := g.toHomeomorph
  measurePreserving := g.measurePreserving

@[simp]
theorem toVolPresHomeo2D_apply (g : RigidMotion2D) (p : ℝ × ℝ) :
    g.toVolPresHomeo2D p = g.apply p := rfl

theorem volume_image (g : RigidMotion2D) (A : Set (ℝ × ℝ)) :
    volume (g.apply '' A) = volume A :=
  g.toVolPresHomeo2D.volume_image A

theorem image_comp (g₁ g₂ : RigidMotion2D) (A : Set (ℝ × ℝ)) :
    (g₁.comp g₂).apply '' A = g₁.apply '' (g₂.apply '' A) := by
  ext x
  simp only [mem_image, apply_comp]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨g₂.apply a, ⟨a, ha, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩

theorem image_inv_image (g : RigidMotion2D) (A : Set (ℝ × ℝ)) :
    g.inv.apply '' (g.apply '' A) = A := by
  ext x
  simp only [mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, h⟩
    rw [apply_inv_apply] at h
    rwa [← h]
  · intro hx
    exact ⟨g.apply x, ⟨x, hx, rfl⟩, g.apply_inv_apply x⟩

theorem disjoint_image_inv_iff (g : RigidMotion2D) (A B : Set (ℝ × ℝ)) :
    Disjoint (g.apply '' A) B ↔ Disjoint A (g.inv.apply '' B) := by
  constructor
  · intro h
    rw [Set.disjoint_left]
    rintro a ha ⟨b, hb, rfl⟩
    exact Set.disjoint_left.mp h ⟨g.inv.apply b, ha, g.apply_apply_inv b⟩ hb
  · intro h
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ hb
    exact Set.disjoint_left.mp h ha ⟨g.apply a, hb, g.apply_inv_apply a⟩

theorem disjoint_image_symm_iff (g : RigidMotion2D) (S : Set (ℝ × ℝ)) :
    Disjoint (g.apply '' S) S ↔ Disjoint (g.inv.apply '' S) S := by
  rw [disjoint_image_inv_iff, disjoint_comm]

theorem disjoint_image_iff_left_inv (g₁ g₂ : RigidMotion2D) (A B : Set (ℝ × ℝ)) :
    Disjoint (g₁.apply '' A) (g₂.apply '' B) ↔ Disjoint ((g₂.inv.comp g₁).apply '' A) B := by
  rw [image_comp, disjoint_comm, disjoint_image_inv_iff, disjoint_comm]

end RigidMotion2D

/-- Pairwise RSA non-overlap compatibility on `ℝ²` for congruent rigid copies of `S`. -/
def rsaCompat (S : Set (ℝ × ℝ)) (g₁ g₂ : RigidMotion2D) : Prop :=
  Disjoint (g₁.apply '' S) (g₂.apply '' S)

/-- Fixed-orientation pair excluded-translation set `{t ∈ ℝ² : (R(θ) S + t) ∩ S ≠ ∅}`. -/
def excludedTranslates (S : Set (ℝ × ℝ)) (θ : ℝ) : Set (ℝ × ℝ) :=
  { t | ¬ Disjoint ((RigidMotion2D.mk θ t).apply '' S) S }

private lemma apply_eq_rotLinear_add (θ : ℝ) (t s : ℝ × ℝ) :
    (RigidMotion2D.mk θ t).apply s = RigidMotion2D.rotLinear θ s + t := by
  ext <;> simp [RigidMotion2D.apply, RigidMotion2D.rotLinear]

private lemma excludedTranslates_eq_image (S : Set (ℝ × ℝ)) (θ : ℝ) :
    excludedTranslates S θ =
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2 - RigidMotion2D.rotLinear θ p.1) '' (S ×ˢ S) := by
  ext t
  simp only [excludedTranslates, mem_ofPred_eq, Set.not_disjoint_iff, mem_image, mem_prod]
  constructor
  · rintro ⟨x, ⟨s₁, hs₁, rfl⟩, hs₂⟩
    refine ⟨(s₁, (RigidMotion2D.mk θ t).apply s₁), ⟨hs₁, hs₂⟩, ?_⟩
    rw [apply_eq_rotLinear_add, add_sub_cancel_left]
  · rintro ⟨⟨s₁, s₂⟩, ⟨hs₁, hs₂⟩, rfl⟩
    refine ⟨s₂, ⟨s₁, hs₁, ?_⟩, hs₂⟩
    rw [apply_eq_rotLinear_add, add_sub_cancel]

/-- Normalized uniform orientation probability measure `(2π)⁻¹ · volume|_{[0, 2π]}` on `ℝ`. -/
def orientMeasure : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Icc (0 : ℝ) (2 * Real.pi))

instance isProbabilityMeasure_orientMeasure : IsProbabilityMeasure orientMeasure where
  measure_univ := by
    unfold orientMeasure
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, Real.volume_Icc, sub_zero]
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h2pi_pos).ne' ENNReal.ofReal_ne_top

/-- Orientation-averaged pair excluded area
`E(S) = (2π)⁻¹ ∫_0^{2π} vol(excludedTranslates S θ) dθ`. -/
def avgExcludedArea (S : Set (ℝ × ℝ)) : ℝ≥0∞ :=
  ∫⁻ θ, volume (excludedTranslates S θ) ∂orientMeasure

theorem avgExcludedArea_lt_top {S : Set (ℝ × ℝ)} (hS : IsCompact S) :
    avgExcludedArea S < ⊤ := by
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let R' : ℝ := max R 0
  have hR'_nonneg : 0 ≤ R' := le_max_right R 0
  have hsub_disk : ∀ θ : ℝ, excludedTranslates S θ ⊆ closedDisk (0, 0) (3 * R') := by
    intro θ t ht
    rw [excludedTranslates_eq_image] at ht
    obtain ⟨⟨s₁, s₂⟩, ⟨hs₁, hs₂⟩, rfl⟩ := ht
    have hnorm1 : ‖s₁‖ ≤ R' := (mem_closedBall_zero_iff.mp (hR hs₁)).trans (le_max_left R 0)
    have hnorm2 : ‖s₂‖ ≤ R' := (mem_closedBall_zero_iff.mp (hR hs₂)).trans (le_max_left R 0)
    have h1a : |s₁.1| ≤ R' := (norm_fst_le s₁).trans hnorm1
    have h1b : |s₁.2| ≤ R' := (norm_snd_le s₁).trans hnorm1
    have h2a : |s₂.1| ≤ R' := (norm_fst_le s₂).trans hnorm2
    have h2b : |s₂.2| ≤ R' := (norm_snd_le s₂).trans hnorm2
    have hd1 : euclidDistSq2 s₁ (0, 0) ≤ 2 * R' ^ 2 := by
      unfold euclidDistSq2
      have hsq1 : s₁.1 ^ 2 ≤ R' ^ 2 := by nlinarith [abs_le.mp h1a]
      have hsq2 : s₁.2 ^ 2 ≤ R' ^ 2 := by nlinarith [abs_le.mp h1b]
      linarith
    have hd2 : euclidDistSq2 s₂ (0, 0) ≤ 2 * R' ^ 2 := by
      unfold euclidDistSq2
      have hsq1 : s₂.1 ^ 2 ≤ R' ^ 2 := by nlinarith [abs_le.mp h2a]
      have hsq2 : s₂.2 ^ 2 ≤ R' ^ 2 := by nlinarith [abs_le.mp h2b]
      linarith
    have hrot_d : euclidDistSq2 (RigidMotion2D.rotLinear θ s₁) (0, 0) = euclidDistSq2 s₁ (0, 0) := by
      unfold euclidDistSq2 RigidMotion2D.rotLinear
      simp only [LinearMap.coe_mk, AddHom.coe_mk, sub_zero]
      have hsc := Real.sin_sq_add_cos_sq θ
      nlinarith [sq_nonneg s₁.1, sq_nonneg s₁.2]
    change euclidDistSq2 (s₂ - RigidMotion2D.rotLinear θ s₁) (0, 0) ≤ (3 * R') ^ 2
    have htri : euclidDistSq2 (s₂ - RigidMotion2D.rotLinear θ s₁) (0, 0) ≤
        2 * (euclidDistSq2 s₂ (0, 0) + euclidDistSq2 (RigidMotion2D.rotLinear θ s₁) (0, 0)) := by
      unfold euclidDistSq2
      simp only [Prod.fst_sub, Prod.snd_sub, sub_zero]
      nlinarith [sq_nonneg (s₂.1 + (RigidMotion2D.rotLinear θ s₁).1),
        sq_nonneg (s₂.2 + (RigidMotion2D.rotLinear θ s₁).2)]
    rw [hrot_d] at htri
    nlinarith
  have hbound : ∀ θ : ℝ, volume (excludedTranslates S θ) ≤ volume (closedDisk (0, 0) (3 * R')) :=
    fun θ => measure_mono (hsub_disk θ)
  calc avgExcludedArea S
      ≤ ∫⁻ _, volume (closedDisk (0, 0) (3 * R')) ∂orientMeasure := lintegral_mono hbound
    _ = volume (closedDisk (0, 0) (3 * R')) := by simp
    _ < ⊤ := by
      rw [volume_closedDisk (by positivity : 0 ≤ 3 * R')]
      exact ENNReal.ofReal_lt_top

end RsaFormal
