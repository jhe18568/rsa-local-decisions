import SoftShelteringPoissonRain.DiskDecision.Ground

/-! # Completing an independent family by a square change of variables -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {α : Type} [Fintype α]

theorem covectors_onto {f : α → V →L[ℝ] ℝ} (hi : LinearIndependent ℝ f) :
    Function.Surjective (ContinuousLinearMap.pi f) := by
  let D := (ContinuousLinearMap.pi f).toLinearMap
  change Function.Surjective D
  rw [← LinearMap.range_eq_top]
  by_contra hn
  obtain ⟨g,hg,hk⟩ := D.range.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hn)
  let c (i : α) := g (Pi.single i 1)
  have he (y : α → ℝ) : ∑ i, c i * y i = g y := by
    have hs : ∑ i, y i • (Pi.single i 1 : α → ℝ) = y := by
      funext j
      rw [Finset.sum_apply]
      simp [Pi.single_apply]
    conv => rhs; rw [← hs,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]
  have hm : ∑ i, c i • f i = 0 := by
    ext v
    rw [sum_apply]
    change ∑ i, c i * D v i = 0
    rw [he]
    exact hk ⟨v,rfl⟩
  have hh := Fintype.linearIndependent_iff.mp hi c hm
  apply hg
  apply LinearMap.ext
  intro y
  rw [← he]
  simp [hh]

variable [FiniteDimensional ℝ V] {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [FiniteDimensional ℝ U]

omit [FiniteDimensional ℝ V] in
theorem section_exists (D : V →L[ℝ] U) (hd : Function.Surjective D) :
    ∃ L : U →L[ℝ] V, ∀ u, D (L u) = u := by
  obtain ⟨L,hL⟩ := D.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hd)
  exact ⟨LinearMap.toContinuousLinearMap L,fun u => DFunLike.congr_fun hL u⟩

def enlarged (L : U →L[ℝ] V) (f : V → U) (v : V × U) := (v.1 + L v.2,f v.1)

def blockMap (L : U →L[ℝ] V) (D : V →L[ℝ] U) : V × U →L[ℝ] V × U :=
  let P := ContinuousLinearMap.fst ℝ V U
  let Q := ContinuousLinearMap.snd ℝ V U
  (P + L.comp Q).prod (D.comp P)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ U] in
theorem block_injective {L : U →L[ℝ] V} {D : V →L[ℝ] U} (hL : ∀ u, D (L u) = u) :
    Function.Injective (blockMap L D) := by
  rintro ⟨v,u⟩ ⟨v',u'⟩ h
  change (v+L u,D v) = (v'+L u', D v') at h
  have hh := congrArg D (Prod.mk.inj h).1
  rw [map_add,map_add,hL,hL,(Prod.mk.inj h).2] at hh
  have he := add_left_cancel hh
  subst u'
  exact Prod.ext (add_right_cancel (Prod.mk.inj h).1) rfl

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ U] in
theorem block_derivative {L : U →L[ℝ] V} {D : V →L[ℝ] U} {x : V} {f : V → U}
    (hf : HasStrictFDerivAt f D x) :
    HasStrictFDerivAt (enlarged L f) (blockMap L D) (x,0) := by
  let P := ContinuousLinearMap.fst ℝ V U
  let Q := ContinuousLinearMap.snd ℝ V U
  exact (P.hasStrictFDerivAt.fun_add (L.comp Q).hasStrictFDerivAt).prodMk
    (hf.comp (x,0) P.hasStrictFDerivAt)

theorem enlarged_chart {f : V → U} {x : V} {D : V →L[ℝ] U}
    (hf : HasStrictFDerivAt f D x) (hd : Function.Surjective D) :
    ∃ (L : U →L[ℝ] V) (e : (V × U) ≃L[ℝ] V × U),
      HasStrictFDerivAt (enlarged L f) (e : V × U →L[ℝ] V × U) (x,0) := by
  obtain ⟨L,hL⟩ := section_exists D hd
  have hi := block_injective hL
  have hb : Function.Bijective (blockMap L D).toLinearMap :=
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  exact ⟨L,(LinearEquiv.ofBijective _ hb).toContinuousLinearEquiv,block_derivative hf⟩

end RsaFormal.ForceFront.DiskDecision
