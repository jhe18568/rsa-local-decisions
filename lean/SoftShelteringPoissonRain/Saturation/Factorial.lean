import SoftShelteringPoissonRain.Saturation.Chains

/-! # The factorial depth bound uses the actual uniform conflict mass -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

open SoftSheltering

abbrev ambient : Measure Atom := poseMeasure.prod volume

def intensity (Ω : Set Pose) := ambient.restrict (Ω ×ˢ Ioi (0:ℝ))

instance intensity_loc (Ω : Set Pose) : IsFiniteMeasureOnCompacts (intensity Ω) := by
  unfold intensity
  infer_instance

abbrev law (Ω : Set Pose) := spray (intensity Ω)

theorem raw_inside {Ω : Set Pose} (hΩ : MeasurableSet Ω) :
    ∀ᵐ ω ∂law Ω, raw ω ⊆ Ω ×ˢ Ioi (0:ℝ) :=
  supported (hΩ.prod measurableSet_Ioi) (ae_restrict_mem (hΩ.prod measurableSet_Ioi))

theorem ban_mass (S : Scene) (p : Pose) :
    poseMeasure (ban S p) = ENNReal.ofReal (shapeE S.K) := by
  have he : ban S p = Prod.mk p ⁻¹' movingCollisionSet (interior S.K) := by
    ext q
    exact ⟨sym S,sym S⟩
  rw [he,moving_preimage,shapeE,measureReal_def,ENNReal.ofReal_toReal (shapeE_finite S)]
  exact relative_fiber_mass (root_open S) (root_period _) p

def powerCost (E : ℝ) (n : ℕ) (t : ℝ) := ENNReal.ofReal ((E*t)^n/n.factorial)

theorem power_mono {E s t : ℝ} (hE : 0 ≤ E) (n : ℕ) (hs : 0 ≤ s) (ht : s ≤ t) :
    powerCost E n s ≤ powerCost E n t :=
  ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg hE hs) (mul_le_mul_of_nonneg_left ht hE) n)
      (Nat.cast_nonneg _))

theorem power_step (S : Scene) (p : Atom) (hp : 0 ≤ p.2) (n : ℕ) :
    (∫⁻ q in ban S p.1 ×ˢ Ioo 0 p.2, powerCost (shapeE S.K) n q.2 ∂ambient) =
      powerCost (shapeE S.K) (n+1) p.2 := by
  let E := shapeE S.K
  have hE : 0 < E := (shape_ceiling S).1
  let f (s : ℝ) := (E*s)^n / (n.factorial:ℝ)
  have hc : Continuous f := by unfold f; fun_prop
  have hi : IntegrableOn f (Ioo 0 p.2) :=
    hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have he : (∫⁻ s in Ioo 0 p.2, powerCost E n s) =
      ENNReal.ofReal (E^n/(n.factorial:ℝ) * (p.2^(n+1)/(n+1:ℝ))) := by
    change (∫⁻ s in Ioo 0 p.2, ENNReal.ofReal (f s)) = _
    rw [← ofReal_integral_eq_lintegral_ofReal hi.integrable,← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hp]
    · have he' (s) : f s = E^n / (n.factorial:ℝ) * s^n := by unfold f; rw [mul_pow]; ring
      simp_rw [he']
      rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (by omega),sub_zero]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have := hs.1
      unfold f
      positivity
  have hm : Measurable (fun q : Atom => powerCost (shapeE S.K) n q.2) :=
    (hc.measurable.comp measurable_snd).ennreal_ofReal
  rw [ambient,← Measure.prod_restrict,lintegral_prod _ hm.aemeasurable]
  change (∫⁻ _ in ban S p.1, (∫⁻ y in Ioo 0 p.2, powerCost E n y) ∂poseMeasure) = _
  rw [setLIntegral_const,ban_mass,he,mul_comm,← ENNReal.ofReal_mul hE.le]
  unfold powerCost E
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ,mul_pow]
  congr 1
  field_simp
  ring

theorem reach_factorial (S : Scene) {μ : Measure Atom} [IsFiniteMeasure μ]
    (hμ : μ ≤ ambient) (ht : ∀ᵐ q ∂μ, 0 < q.2) (n : ℕ) (p : Atom) (hp : 0 ≤ p.2) :
    process μ {a | chain S (pts a) n p} ≤ powerCost (shapeE S.K) n p.2 := by
  induction n generalizing p with
  | zero => simp [chain,powerCost]
  | succ n ih =>
    let B := ban S p.1 ×ˢ Ioo 0 p.2
    have hb : MeasurableSet B := (ban_meas S _).prod measurableSet_Ioo
    have hx : ∀ᵐ a ∂process μ, inside (Prod.snd ⁻¹' Ioi (0:ℝ)) a :=
      process_inside μ (measurableSet_Ioi.preimage measurable_snd) ht
    have he : process μ {a | chain S (pts a) (n+1) p} ≤
        process μ {a | reaches S (pts a) B n} := by
      apply measure_mono_ae
      filter_upwards [hx] with a ha
      rintro ⟨q,⟨j,rfl⟩,⟨ht',hc⟩,hh⟩
      exact ⟨_,⟨j,rfl⟩,⟨sym S hc,ha j,ht'⟩,hh⟩
    refine (he.trans (reach_step S μ hb n)).trans ?_
    rw [← power_step S p hp n]
    exact (setLIntegral_mono' hb (g := fun q => powerCost (shapeE S.K) n q.2)
      (fun q hq => ih q hq.2.1.le)).trans
      (lintegral_mono' (Measure.restrict_mono Subset.rfl hμ) le_rfl)

end RsaFormal.ForceFront.Saturation
