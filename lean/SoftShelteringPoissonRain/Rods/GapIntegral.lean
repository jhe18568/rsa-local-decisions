import SoftShelteringPoissonRain.Rods.Early

/-! # The length-weighted integral representation of the first decision tail -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real


variable {u t : ℝ}

theorem undecided_length (hu : 0 < u) :
    volume (groundPart guaranteedPartᶜ u) = ENNReal.ofReal (gapWeight u) := by
  have he : groundPart guaranteedPartᶜ u = Ioo 0 (1+u) \ groundPart guaranteedPart u := by
    ext x
    simp only [groundPart,mem_inter_iff,Set.mem_sdiff,mem_preimage,mem_compl_iff]
    tauto
  have hm : MeasurableSet (groundPart guaranteedPart u) :=
    (guaranteedPart_meas.preimage measurable_prodMk_left).inter measurableSet_Ioo
  have hf : volume (groundPart guaranteedPart u) ≠ ⊤ := by
    rw [guaranteed_length hu]; finiteness
  rw [he,measure_sdiff (show groundPart guaranteedPart u ⊆ Ioo 0 (1+u) from inter_subset_right) hm.nullMeasurableSet hf,Real.volume_Ioo,
    guaranteed_length hu,sub_zero,gapWeight,ite_eq_right hu.not_ge]
  split
  · rename_i h
    rw [← ENNReal.ofReal_sub _ (sub_nonneg.mpr h),show 1+u-(1-u) = 2*u by ring]
  · rename_i h
    rw [ENNReal.ofReal_of_nonpos (by linarith : 1-u ≤ 0),tsub_zero]

theorem decision_gap (z : ℝ) (ht : 0 < t) :
    {ω | ENNReal.ofReal t < decisionAt z ω} =ᵐ[storm] gapEvent z t guaranteedPartᶜ := by
  filter_upwards [good,clean_ae z,observed_cut t,nearest_ae z ht,decision_rule z,
    waiting_distances z ht] with ω h hc he hn hd hw
  have hc' := hc.sub (show past t (raw ω) ⊆ raw ω from inter_subset_left)
  have hu : ENNReal.ofReal t < decisionAt z ω ↔ undecided z (past t (raw ω)) := by
    rw [(hd t ht.le).1,he,raw_cut]; rfl
  have hv : ENNReal.ofReal t < oldClock z ω ↔ distances z t ω ∈ liveDomain := by
    rw [old_path h z ht.le,he,raw_cut]
    exact hn.active hc'
  have hm : (decisionAt z ω ≤ ENNReal.ofReal t ∧ ENNReal.ofReal t < oldClock z ω) ↔
      distances z t ω ∈ liveDomain ∧ toGap (distances z t ω) ∈ guaranteedPart :=
    hw.to_iff.trans sure_iff
  apply propext
  change ENNReal.ofReal t < decisionAt z ω ↔
    distances z t ω ∈ liveDomain ∧ toGap (distances z t ω) ∉ guaranteedPart
  constructor
  · intro hh
    have ha := (hn.active hc').mp (undecided_active (h.sub inter_subset_left) hc' (hu.mp hh))
    exact ⟨ha,fun h' => hh.not_ge (hm.mpr ⟨ha,h'⟩).1⟩
  · rintro ⟨ha,h'⟩
    exact lt_of_not_ge fun h'' => h' (hm.mp ⟨h'',hv.mpr ha⟩).2

theorem decision_weight (z : ℝ) (ht : 0 < t) :
    storm {ω | ENNReal.ofReal t < decisionAt z ω} =
      ∫⁻ u in Ioi (0:ℝ), gapDensity t u * ENNReal.ofReal (gapWeight u) := by
  rw [measure_congr (decision_gap z ht),ground_weight z ht guaranteedPart_meas.compl]
  exact setLIntegral_congr_fun measurableSet_Ioi fun _ h =>
    congrArg (_ * ·) (undecided_length h)

def shortWeight (t u : ℝ) := 2*u*exp (-(u*t))
def longWeight (t u : ℝ) := (1+u)*exp (-(u*t))

theorem split_weight (t : ℝ) :
    (∫⁻ u in Ioi (0:ℝ), gapDensity t u * ENNReal.ofReal (gapWeight u)) =
      ENNReal.ofReal (t^2*F t) * ((∫⁻ u in Ioc (0:ℝ) 1, ENNReal.ofReal (shortWeight t u)) +
      ∫⁻ u in Ioi (1:ℝ), ENNReal.ofReal (longWeight t u)) := by
  have hf := F_pos t
  have he : Ioi (0:ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext x; simp only [mem_union,mem_Ioi,mem_Ioc]; grind
  have hd : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) :=
    disjoint_left.mpr fun _ h hh => (show _ < _ from hh).not_ge h.2
  rw [he,Measure.restrict_union hd measurableSet_Ioi,lintegral_add_measure,mul_add,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply congrArg₂ (· + ·)
  · apply setLIntegral_congr_fun measurableSet_Ioc
    intro u hu
    dsimp only
    rw [gapWeight,ite_eq_right hu.1.not_ge,ite_eq_left hu.2,gapDensity,shortWeight,
      ENNReal.ofReal_mul (by positivity : 0 ≤ t^2 * F t),
      ENNReal.ofReal_mul (by linarith [hu.1] : 0 ≤ 2*u)]
    ac_rfl
  · apply setLIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hu' : 1 < u := hu
    dsimp only
    rw [gapWeight,ite_eq_right (by linarith),ite_eq_right hu'.not_ge,gapDensity,longWeight,
      ENNReal.ofReal_mul (by positivity : 0 ≤ t^2 * F t),
      ENNReal.ofReal_mul (by linarith : 0 ≤ 1+u)]
    ac_rfl

theorem decision_integrals (z : ℝ) (ht : 0 < t) :
    storm.real {ω | ENNReal.ofReal t < decisionAt z ω} =
      t^2*F t * ((∫ u in (0:ℝ)..1, 2*u*exp (-(u*t))) +
        ∫ u in Ioi (1:ℝ), (1+u)*exp (-(u*t))) := by
  have he := (decision_weight z ht).trans (split_weight t)
  have hc : 0 < t^2*F t := mul_pos (by positivity) (F_pos t)
  have hf := mt (fun h => he.trans h)
    (measure_ne_top storm {ω | ENNReal.ofReal t < decisionAt z ω})
  have hs := ENNReal.add_ne_top.mp (fun hn => hf
    ((ENNReal.mul_eq_top).mpr (.inl ⟨(ENNReal.ofReal_pos.mpr hc).ne',hn⟩)))
  have h₁ : 0 ≤ᵐ[volume.restrict (Ioc 0 1)] shortWeight t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have := hx.1
    unfold shortWeight; positivity
  have h₂ : 0 ≤ᵐ[volume.restrict (Ioi 1)] longWeight t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have := zero_lt_one.trans (show 1 < x from hx)
    unfold longWeight; positivity
  have hm : Measurable (shortWeight t) := by unfold shortWeight; fun_prop
  have hm' : Measurable (longWeight t) := by unfold longWeight; fun_prop
  rw [measureReal_def,he,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le,
    ENNReal.toReal_add hs.1 hs.2,intervalIntegral.integral_of_le zero_le_one,
    ← integral_eq_lintegral_of_nonneg_ae h₁ hm.aestronglyMeasurable,
    ← integral_eq_lintegral_of_nonneg_ae h₂ hm'.aestronglyMeasurable]
  rfl

end RsaFormal.ForceFront.Rods
