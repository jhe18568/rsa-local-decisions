import SoftShelteringPoissonRain.Pocket.Rational

/-! # Why arbitrary fixed-time versions cannot define the entry time over the continuum -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {t : ℝ}

def markNow (t : ℝ) := {ω | ∃ p ∈ raw ω, p.2 = t}

theorem markNow_joint : MeasurableSet {u : ℝ × Sample | u.2 ∈ markNow u.1} :=
  (search measurable_snd (P := fun u p => p.2 = u.1)
    (measurableSet_eq_fun measurable_snd.snd measurable_fst.fst).mem).setOf

theorem markNow_adapted (t : ℝ) : MeasurableSet[rainHistory t] (markNow t) := by
  let E : Set Sky := {X | ∃ p ∈ X, p.2 = t}
  have he : (fun ω => raw (arrivals t ω)) ⁻¹' E = markNow t := by
    ext ω
    simp only [mem_preimage,arrivals,raw_cut,markNow,E,mem_ofPred_eq]
    exact ⟨fun ⟨p,hp,ht⟩ => ⟨p,hp.1,ht⟩,fun ⟨p,hp,ht⟩ => ⟨p,⟨hp,ht.le⟩,ht⟩⟩
  refine ⟨E,?_,he⟩
  change MeasurableSet ((fun ω => raw (arrivals t ω)) ⁻¹' E)
  rw [he]
  exact markNow_joint.preimage (measurable_prodMk_left (x := t))

theorem markNow_null (t : ℝ) : law plane (markNow t) = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [Saturation.cutoff plane t] with ω hh
  rintro ⟨p,hp,ht⟩
  exact ht.not_lt (hh.symm.subset ⟨hp,ht.le⟩).2

theorem early_mark (ht : 0 < t) : ∀ᵐ ω ∂law plane, ∃ p ∈ raw ω, p.2 ∈ Ioo 0 t := by
  have he : Tendsto (fun r : ℝ => ENNReal.ofReal (exp (-(t * (π*r^2)))))
      atTop (nhds 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop pi_pos).const_mul_atTop ht)))
  rw [ae_iff]
  refine le_bot_iff.mp (ge_of_tendsto he ?_)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
  have h := future_void (ball_meas 0 r)
    ((Disk.win_compact 0 r).isBounded.subset (Round.ball_sub 0 r))
    (Ω := plane) (fun _ h => h.1) (t := 0) le_rfl ht.le
  rw [fresh_zero,zero_add,measureReal_def,ball_mass _ hr,ENNReal.toReal_ofReal (by positivity),
    mul_comm _ t] at h
  rw [← h]
  exact measure_mono fun _ hn p hp hh => hn ⟨p,hp,hh.2⟩

/-- Change only the null event of a proposal at exactly t anywhere
on the plane. This remains jointly measurable and adapted. -/
def altered (z : Point) (t : ℝ) (ω : Sample) :=
  if ω ∈ markNow t then 1 else forecast z t ω

theorem altered_joint (z) : Measurable (fun p : ℝ × Sample => altered z p.1 p.2) :=
  Measurable.ite markNow_joint measurable_const (forecast_joint z)

theorem altered_version (z : Point) (ht : 0 ≤ t) :
    Measurable[rainHistory t] (altered z t) ∧
    altered z t =ᵐ[law plane] probabilityGiven (rainHistory t) (finalHit z) ∧
    (fun ω => 1 - altered z t ω) =ᵐ[law plane] probabilityGiven (rainHistory t) (finalHit z)ᶜ := by
  obtain ⟨h₁,h₂,_⟩ := information_order z t
  obtain ⟨h₃,h₄⟩ := forecast_law z ht (h₁.trans h₂) le_rfl
  have he : altered z t =ᵐ[law plane] forecast z t :=
    (measure_eq_zero_iff_ae_notMem.mp (markNow_null t)).mono fun _ hh => ite_eq_right hh
  exact ⟨Measurable.ite (markNow_adapted t) measurable_const
    ((forecast_adapted _ _).mono (h₁.trans h₂) le_rfl),he.trans h₃,
    EventuallyEq.trans (he.mono fun _ hh => congrArg (1 - ·) hh) h₄⟩

theorem altered_rationals (z : Point) :
    rationalDecision (fun q => {ω | altered z q ω ∈ Ioo (0:ℝ) 1}) =ᵐ[law plane]
      decisionAt z := by
  apply rational_invariant
  intro q hq
  refine EventuallyEq.trans ?_ (uncertain_ae z (by exact_mod_cast hq : 0 ≤ (q:ℝ)))
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (markNow_null q)] with ω h
  exact propext (by simp only [uncertain,mem_ofPred_eq,altered,ite_eq_right h])

theorem version_pitfall (z : Point) :
    ∀ᵐ ω ∂law plane,
      sInf {t : ℝ | 0 ≤ t ∧ altered z t ω ∉ Ioo (0:ℝ) 1} = 0 ∧
      0 < (decisionAt z ω).toReal := by
  have hh (q : ℚ) : ∀ᵐ ω ∂law plane, 0 < (q:ℝ) → ∃ p ∈ raw ω, p.2 ∈ Ioo 0 (q:ℝ) := by
    by_cases hq : 0 < (q:ℝ)
    · exact (early_mark hq).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hq h).elim
  filter_upwards [ae_all_iff.mpr hh,pending_endpoints z] with ω hw hd
  let A := {t : ℝ | 0 ≤ t ∧ altered z t ω ∉ Ioo (0:ℝ) 1}
  have hx (u : ℝ) (hu : 0 < u) : ∃ t ∈ A, t < u := by
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hu
    obtain ⟨p,hp,hp₁,hp₂⟩ := hw q hq
    have hm : ω ∈ markNow p.2 := ⟨p,hp,rfl⟩
    exact ⟨p.2,⟨hp₁.le,by simp [altered,hm]⟩,hp₂.trans hq'⟩
  obtain ⟨s,hs,_⟩ := hx 1 zero_lt_one
  have hb : BddBelow A := ⟨0,fun _ h => h.1⟩
  refine ⟨le_antisymm (le_of_forall_gt_imp_ge_of_dense ?_)
    (le_csInf ⟨s,hs⟩ fun _ h => h.1),hd.1⟩
  intro u hu
  obtain ⟨t,ht,ht'⟩ := hx u hu
  exact (csInf_le hb ht).trans ht'.le

end RsaFormal.ForceFront.Pocket
