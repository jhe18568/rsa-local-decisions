/-
Copyright (c) 2026 PHY4217 ZG01 RSA FYP.
-/

import SingleOrientationAndHoleBarrier.History
import SingleOrientationAndHoleBarrier.Disks
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Connected.Basic
import Mathlib.Algebra.Order.Floor.Ring

noncomputable section

open Set MeasureTheory Topology
open scoped Real ENNReal

namespace RsaFormal

private lemma complex_norm_sq_sub (z : ℂ) (c : ℝ × ℝ) :
    ‖z - (⟨c.1, c.2⟩ : ℂ)‖ ^ 2 = euclidDistSq2 (z.re, z.im) c := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  unfold euclidDistSq2
  simp only [Complex.sub_re, Complex.sub_im]
  ring

/-- Exact 2D Lebesgue measure of `closedDisk c R` is `π R²` (`R ≥ 0`). -/
theorem volume_closedDisk {c : ℝ × ℝ} {R : ℝ} (hR : 0 ≤ R) :
    volume (closedDisk c R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  have hpre : Complex.measurableEquivRealProd ⁻¹' closedDisk c R =
      Metric.closedBall (⟨c.1, c.2⟩ : ℂ) R := by
    ext z
    simp only [mem_preimage, Complex.measurableEquivRealProd_apply, closedDisk, mem_ofPred_eq,
      Metric.mem_closedBall, dist_eq_norm]
    rw [← complex_norm_sq_sub]
    constructor
    · intro h
      nlinarith [norm_nonneg (z - (⟨c.1, c.2⟩ : ℂ))]
    · intro h
      nlinarith [norm_nonneg (z - (⟨c.1, c.2⟩ : ℂ))]
  have hvol := Complex.volume_preserving_equiv_real_prod.measure_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding (closedDisk c R)
  rw [← hvol, hpre, Complex.volume_closedBall]
  rw [← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_mul (by positivity), mul_comm]

/-- Volume-preserving homeomorphism of `ℝ²` (abstracting all planar rigid motions:
translations, rotations, and reflections). -/
structure VolPresHomeo2D where
  toHomeomorph : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)
  measurePreserving : MeasurePreserving toHomeomorph volume volume

instance : CoeFun VolPresHomeo2D (fun _ => ℝ × ℝ → ℝ × ℝ) where
  coe g := g.toHomeomorph

lemma VolPresHomeo2D.volume_image (g : VolPresHomeo2D) (A : Set (ℝ × ℝ)) :
    volume (g '' A) = volume A := by
  have hme : MeasurableEmbedding g.toHomeomorph :=
    g.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hpre : g.toHomeomorph ⁻¹' (g.toHomeomorph '' A) = A :=
    Set.preimage_image_eq A g.toHomeomorph.injective
  have h := g.measurePreserving.measure_preimage_emb hme (g.toHomeomorph '' A)
  rw [hpre] at h
  exact h.symm

end RsaFormal
