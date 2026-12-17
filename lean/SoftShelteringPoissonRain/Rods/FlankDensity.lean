import SoftShelteringPoissonRain.Rods.Flanks

/-! # Identifying the two-dimensional measure on the open set of live gaps -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real


def gapDensity (t u : ℝ) := ENNReal.ofReal (t^2 * F t * exp (-(u*t)))

def slack (x : ℝ × ℝ) := x.1+x.2-2

def distanceDensity (t : ℝ) := volume.withDensity (gapDensity t ∘ slack)

def liveDomain := {x : ℝ × ℝ | 1 < x.1 ∧ 0 < x.2 ∧ 2 < x.1+x.2}

theorem liveDomain_meas : MeasurableSet liveDomain :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_const (measurable_fst.add measurable_snd)))

theorem slack_meas : Measurable slack :=
  (measurable_fst.add measurable_snd).sub measurable_const

theorem gapDensity_meas (t) : Measurable (gapDensity t) := by
  unfold gapDensity
  fun_prop

variable {t l r : ℝ}

theorem exp_tail (ht : 0 < t) (a : ℝ) :
    (∫⁻ x in Ici a, ENNReal.ofReal (exp (-t*x))) = ENNReal.ofReal (exp (-t*a)/t) := by
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici,← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) a)
    (Eventually.of_forall fun _ => (exp_pos _).le),integral_exp_mul_Ioi (neg_lt_zero.mpr ht),
    neg_div_neg_eq]

theorem density_tail (ht : 0 < t) (l r) :
    distanceDensity t (Ici l ×ˢ Ici r) = ENNReal.ofReal (exp (-((l+r-2)*t)) * F t) := by
  have hm := gapDensity_meas t |>.comp slack_meas
  let C := t^2 * F t * exp (2*t)
  have hC : 0 < C := by have := F_pos t; unfold C; positivity
  let f := fun u : ℝ => ENNReal.ofReal (exp (-t*u))
  have hh (a b : ℝ) : (gapDensity t ∘ slack) (a,b) = ENNReal.ofReal C * (f a * f b) := by
    unfold gapDensity slack C f
    rw [Function.comp_apply,← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul hC.le,
      mul_assoc (t^2*F t),← exp_add,← exp_add]
    congr 3
    ring
  rw [distanceDensity,withDensity_apply _ (measurableSet_Ici.prod measurableSet_Ici),
    Measure.volume_eq_prod,← Measure.prod_restrict,lintegral_prod _ hm.aemeasurable]
  simp_rw [hh,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  unfold C f
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,exp_tail ht]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    exp_tail ht,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul hC.le]
  congr 1
  rw [div_mul_div_comm,← exp_add]
  rw [show -((l+r-2)*t) = 2*t+(-t*l + -t*r) by ring,exp_add (2*t)]
  unfold C
  field_simp

/-- Upper rectangles determine a finite joint measure. Only the left
measure needs to be known finite in advance. -/
theorem rect_ext {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (h : ∀ l r : ℝ, μ (Ici l ×ˢ Ici r) = ν (Ici l ×ˢ Ici r)) : μ = ν := by
  have h₁ (r : ℝ) {A : Set ℝ} (ha : MeasurableSet A) :
      μ (A ×ˢ Ici r) = ν (A ×ˢ Ici r) := by
    have he (ρ : Measure (ℝ × ℝ)) {B : Set ℝ} (hb : MeasurableSet B) :
        ((ρ.restrict (Prod.snd ⁻¹' Ici r)).map Prod.fst) B = ρ (B ×ˢ Ici r) := by
      rw [Measure.map_apply measurable_fst hb,Measure.restrict_apply (hb.preimage measurable_fst)]
      rfl
    rw [← he μ ha,← he ν ha]
    exact congrArg (fun σ : Measure ℝ => σ A) (Measure.ext_of_Ici _ _
      fun a => (he μ measurableSet_Ici).trans ((h a r).trans (he ν measurableSet_Ici).symm))
  apply Measure.ext_prod
  intro A B ha hb
  have he (ρ : Measure (ℝ × ℝ)) {U : Set ℝ} (hu : MeasurableSet U) :
      ((ρ.restrict (Prod.fst ⁻¹' A)).map Prod.snd) U = ρ (A ×ˢ U) := by
    rw [Measure.map_apply measurable_snd hu,Measure.restrict_apply (hu.preimage measurable_snd),
      inter_comm]
    rfl
  rw [← he μ hb,← he ν hb]
  exact congrArg (fun σ : Measure ℝ => σ B) (Measure.ext_of_Ici _ _
    fun b => (he μ measurableSet_Ici).trans ((h₁ b ha).trans (he ν measurableSet_Ici).symm))

theorem joint_restrict (z) (ht : 0 < t) (hl : 0 ≤ l) (hr : 0 ≤ r) (h : 2 ≤ l+r) :
    (jointLaw z t).restrict (Ici l ×ˢ Ici r) =
      (distanceDensity t).restrict (Ici l ×ˢ Ici r) := by
  apply rect_ext
  intro a b
  have he : (Ici a ×ˢ Ici b) ∩ (Ici l ×ˢ Ici r) =
      (Ici (max a l) ×ˢ Ici (max b r)) := by
    ext p
    simp
  have ha := le_max_right a l
  have hb := le_max_right b r
  rw [Measure.restrict_apply (measurableSet_Ici.prod measurableSet_Ici),
    Measure.restrict_apply (measurableSet_Ici.prod measurableSet_Ici),he,
    joint_tail z ht (hl.trans ha) (hr.trans hb) (h.trans (add_le_add ha hb)),density_tail ht]

/-- On the live domain L > 1, R > 0, L + R > 2, the joint law of the
distances to the flanking accepted left endpoints has Lebesgue density
t² F(t) exp(−t (L+R−2)). No gap or midpoint law is assumed. -/
theorem distance_law (z : ℝ) (ht : 0 < t) :
    (jointLaw z t).restrict liveDomain = (distanceDensity t).restrict liveDomain := by
  let J := {ab : ℚ × ℚ // 1 < (ab.1:ℝ) ∧ 0 < (ab.2:ℝ) ∧ 2 < (ab.1:ℝ)+ab.2}
  let S := fun q : J => Ici (q.val.1:ℝ) ×ˢ Ici (q.val.2:ℝ)
  have he : liveDomain = ⋃ q, S q := by
    ext p
    rw [mem_iUnion]
    constructor
    · rintro ⟨ha,hb,hs⟩
      obtain ⟨a,h₁,h₂⟩ := exists_rat_btwn (max_lt ha (show 2-p.2 < p.1 by linarith))
      obtain ⟨b,h₃,h₄⟩ := exists_rat_btwn (max_lt hb
        (show 2-(a:ℝ) < p.2 by linarith [(max_lt_iff.mp h₁).2]))
      exact ⟨⟨(a,b),⟨(max_lt_iff.mp h₁).1,(max_lt_iff.mp h₃).1,
        by dsimp; linarith [(max_lt_iff.mp h₃).2]⟩⟩,h₂.le,h₄.le⟩
    · rintro ⟨q,hq⟩
      exact ⟨q.2.1.trans_le hq.1,q.2.2.1.trans_le hq.2,q.2.2.2.trans_le
        (add_le_add hq.1 hq.2)⟩
  rw [he,Measure.restrict_iUnion_congr]
  exact fun q => joint_restrict z ht (zero_le_one.trans q.2.1.le) q.2.2.1.le q.2.2.2.le

end RsaFormal.ForceFront.Rods
