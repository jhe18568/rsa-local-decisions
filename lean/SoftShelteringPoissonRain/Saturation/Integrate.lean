import SoftShelteringPoissonRain.Saturation.Queries
import SoftShelteringPoissonRain.Saturation.Ground

/-! # From point brackets to a true unit-area bracket on a bounded domain -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

open Filter
namespace Ground
variable (S : Scene)

variable {D : Set Point} {t : ℝ} {l : Cells}

def uniform (D : Set Point) := (volume D)⁻¹ • volume.restrict D

theorem uniform_prob (hd : 0 < volume.real D) : IsProbabilityMeasure (uniform D) := by
  constructor
  rw [uniform,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel (ENNReal.toReal_pos_iff.mp hd).1.ne' (finite_ground hd)

theorem area_uniform (μ : Measure Sample) [IsProbabilityMeasure μ] (hd : 0 < volume.real D) :
    areaMean S μ D = ∫ z, pointProbability S μ z ∂uniform D := by
  rw [area_identity S μ hd,uniform,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,
    inv_mul_eq_div,measureReal_def]

def average (π : Measure Point) (q : Point → Report) : Report :=
  ⟨∫ z, (q z).i ∂π,∫ z, (q z).g ∂π,∫ z, (q z).l ∂π⟩

def Integrated (π : Measure Point) (q : Point → Report) :=
  Integrable (fun z => (q z).i) π ∧ Integrable (fun z => (q z).g) π ∧
    Integrable (fun z => (q z).l) π

theorem average_width {π : Measure Point} [IsProbabilityMeasure π] {q : Point → Report}
    (hi : Integrated π q) :
    (average π q).width 0 = ∫ z, (q z).width 0 ∂π := by
  obtain ⟨h₁,h₂,h₃⟩ := hi
  simp only [average,Report.width,add_zero,sub_zero]
  have hg : Integrable (fun z => (q z).i + (q z).g) π := h₁.add h₂
  have hl : Integrable (fun z => 1 - (q z).l) π := (integrable_const _).sub h₃
  rw [integral_sub hl hg,integral_sub (integrable_const _) h₃,integral_add h₁ h₂,
    integral_const,probReal_univ,one_smul]

theorem integrate_report {π : Measure Point} [IsProbabilityMeasure π] {q : Point → Report}
    {a b : Point → ℝ} (hi : Integrated π q)
    (ha : Integrable a π) (hb : Integrable b π)
    (h : ∀ z, (q z).containsBoth 0 (a z) (b z)) :
    (average π q).containsBoth 0 (∫ z, a z ∂π) (∫ z, b z ∂π) := by
  obtain ⟨h₁,h₂,h₃⟩ := hi
  simp only [average,Report.containsBoth,add_zero,sub_zero] at h ⊢
  have hg : Integrable (fun z => (q z).i + (q z).g) π := h₁.add h₂
  have hl : Integrable (fun z => 1 - (q z).l) π := (integrable_const _).sub h₃
  have hj : Integrable (fun z => 1 - (q z).i) π := (integrable_const _).sub h₁
  have hk : Integrable (fun z => 1 - (q z).i - (q z).l) π := hj.sub h₃
  have h₄ := integral_mono hg ha (fun z => (h z).1.1)
  have h₅ := integral_mono ha hl (fun z => (h z).1.2)
  have h₆ := integral_mono hb hk (fun z => (h z).2.2)
  rw [integral_add h₁ h₂] at h₄
  rw [integral_sub (integrable_const _) h₃,integral_const,probReal_univ,one_smul] at h₅
  rw [integral_sub hj h₃,integral_sub (integrable_const _) h₁,
    integral_const,probReal_univ,one_smul] at h₆
  exact ⟨⟨h₄,h₅⟩,integral_mono h₂ hb (fun z => (h z).2.1),h₆⟩

theorem midpoint_int (U : Scene) (π : Measure Point) [IsProbabilityMeasure π] {f : Point → Test}
    (hm : Joint f) (hu : ∀ z, UnitTest (f z)) {h} (hl : Mesh h 0 U.T l) :
    Integrable (fun z => Qf U l (f z)) π :=
  bounded_integrable (hm.midpoint U l) fun z =>
    ⟨(hu z).Q_nn U l,((hu z).underestimate_test U hl).trans ((hu z).P_bounds U).2⟩

theorem integrated (U : Scene) (π : Measure Point) [IsProbabilityMeasure π]
    {h} (hl : Mesh h 0 U.T l) :
    Integrated π (fun z => (covers S z).report U l) :=
  ⟨midpoint_int U π (hit S) (fun _ => Zone.event_unit (covers S _).I_meas) hl,
    midpoint_int U π (gain S) (fun _ => Zone.event_unit (covers S _).G_meas) hl,
    midpoint_int U π (loss S) (fun _ => Zone.event_unit (covers S _).L_meas) hl⟩

theorem point_probability {μ : Measure Sample} (hr : ∀ᵐ x ∂μ, RegularRain S S.F (raw x))
    (z : Point) :
    expect S μ (Zone.event (covers S z).I) = pointProbability S μ z := by
  rw [expect_event S _ (covers S z).I_meas]
  exact measureReal_congr (hr.mono fun _ h => propext (((covers S z).hit_seen h).trans
    (point_on (S := S) (U := S) rfl rfl h.2.2)))

theorem observed_eq (ht : 0 < t) {g : Test} (hg : Reads g) :
    now S S.F t g = P (setTime S ht) g := by
  refine (finite_expect S (setTime S ht) hg).trans ?_
  apply integral_congr_ae
  filter_upwards [(setTime S ht).raw_support] with a ha
  congr 1
  ext p
  rw [row_seen (S := S) (U := setTime S ht) rfl]
  refine ⟨And.right,fun hp => ⟨?_,hp⟩⟩
  obtain ⟨i,rfl⟩ := (out_mem _ _).mp hp
  exact (accepted_inside (setTime S ht).window.C ha univ i).1

theorem full_time (ht : 0 < t) {h} (hl : Mesh h 0 t l) (z : Point) :
    (covers S z).bounds S.F t (setTime S ht) l 0 := by
  apply (covers S z).assemble S.borel (covers S z).encloses_self ht.le
  intro f hf _
  rw [observed_eq S ht hf.1,sub_zero]
  exact hf.underestimate_test _ hl

theorem area_interval (ht : 0 < t) {h} (hl : Mesh h 0 t l) (hd : 0 < volume.real D) :
    (average (uniform D) (fun z => (covers S z).report (setTime S ht) l)).containsBoth 0
      (areaMean S (law S.F) D) (areaMean S (law S.F) D - areaMean S (old S.F t) D) := by
  have := uniform_prob hd
  have hI (μ : Measure Sample) [IsProbabilityMeasure μ] :
      Integrable (pointProbability S μ) (uniform D) :=
    bounded_integrable (point_measurable S μ) (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩)
  rw [area_uniform S _ hd,area_uniform S _ hd,← integral_sub (hI _) (hI _)]
  refine integrate_report (integrated S _ _ hl) (hI _) ((hI _).sub (hI _)) (fun z => ?_)
  rw [← point_probability S (regular S S.borel),← point_probability S (old_regular S S.borel _)]
  exact (full_time S ht hl z).1

end Ground
end RsaFormal.ForceFront.Saturation
