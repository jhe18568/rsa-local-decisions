import SoftShelteringPoissonRain.Rods.Scan

/-! # The separate clock that waits until all possible hits have been spent -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

open scoped Topology
open Pocket (byTime arrivals)
variable {z t : ℝ}

theorem scan_limit (z t) : Tendsto (fun n => storm.real (visited z t (mesh n) n))
    atTop (𝓝 (storm.real (live z t))) := by
  apply event_limit (fun _ => visited_meas _ _ _ _) (live_meas _ _)
  filter_upwards [good,ae_all_iff.mpr (visited_sound z t)] with ω h hn
  by_cases hu : ω ∈ live z t
  · exact (scan_complete h hu).mono fun _ ht => iff_of_true ht hu
  · exact Eventually.of_forall fun n => iff_of_false (fun he => hu (hn n he)) hu

theorem kernel_cont : Continuous kernel := by
  have h := intervalIntegral.continuous_parametric_primitive_of_continuous
    (μ := volume) (a₀ := 0) (f := fun t u : ℝ => exp (-(u*t))) (by unfold Function.uncurry; fun_prop)
  exact h.comp (continuous_id.prodMk continuous_const)

theorem scan_formula (z : ℝ) (ht : 0 ≤ t) :
    storm.real (live z t) = (1+t) * F t := by
  apply tendsto_nhds_unique (scan_limit z t)
  have hk : Tendsto (fun n => kernel (mesh n*t)) atTop (𝓝 1) := by
    have h₀ : Tendsto mesh atTop (𝓝 0) := tendsto_natCast_atTop_atTop.inv_tendsto_atTop
    have h := kernel_cont.continuousAt.tendsto.comp (h₀.mul_const t)
    rw [zero_mul,show kernel 0 = 1 by simp [kernel]] at h
    exact h
  have hl := ((hk.const_mul t).const_add 1).mul_const (F t)
  rw [mul_one] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hh : 0 < mesh n := by unfold mesh; positivity
  rw [visited_price _ ht hh.le (by unfold mesh; exact mul_inv_le_one)]
  rcases ht.eq_or_lt with rfl|ht
  · simp
  · rw [kernel_value (mul_pos hh ht)]
    unfold mesh
    have hm : (n:ℝ) ≠ 0 := by positivity
    field_simp

def oldClock (z : ℝ) (ω : Sample) :=
  ⨅ q : ℚ, if 0 ≤ q ∧ ω ∉ live z q then ENNReal.ofReal (q:ℝ) else ⊤

theorem old_meas (z) : Measurable (oldClock z) :=
  Measurable.iInf fun _q : ℚ => Measurable.ite
    (measurable_const.and (live_meas z _q).compl.mem).setOf measurable_const measurable_const

theorem future_quiet {ω : Sample} (h : Good (raw ω)) (z t) :
    ∃ v > t, ∀ s ∈ Ioo t v, ∀ p ∈ accepted (raw ω),
      coord p ∈ Icc (z-2) (z+1) → p.2 < s → p.2 ≤ t := by
  let A := {p ∈ accepted (raw ω) | coord p ∈ Icc (z-2) (z+1) ∧ t < p.2}
  have hf : A.Finite := (local_finite h (z-2) (z+1)).subset fun _ hp => ⟨hp.1,hp.2.1⟩
  rcases A.eq_empty_or_nonempty with he|ha
  · exact ⟨t+1,lt_add_one _,fun _ _ p hp hc _ => le_of_not_gt fun ht =>
      (notMem_empty _ (he.subset ⟨hp,hc,ht⟩))⟩
  obtain ⟨p,hp,hm⟩ := hf.toFinset.exists_min_image Prod.snd (hf.toFinset_nonempty.mpr ha)
  exact ⟨p.2,(hf.mem_toFinset.mp hp).2.2,fun s hs q hq hc he => le_of_not_gt fun ht =>
    (he.trans hs.2).not_ge (hm q (hf.mem_toFinset.mpr ⟨hq,hc,ht⟩))⟩

theorem old_path {ω : Sample} (h : Good (raw ω)) (z : ℝ) (ht : 0 ≤ t) :
    ENNReal.ofReal t < oldClock z ω ↔ active z (raw (arrivals t ω)) := by
  have hr : Good (raw (arrivals t ω)) := h.sub ((raw_cut _ _).subset.trans inter_subset_left)
  rw [← possible_iff hr]
  constructor
  · intro he
    obtain ⟨s,_,hs,hs'⟩ := ENNReal.lt_iff_exists_real_btwn.mp he
    obtain ⟨q,ha,hb⟩ := exists_rat_btwn (ENNReal.ofReal_lt_ofReal_iff'.mp hs).1
    have hn : ω ∈ live z q := by
      by_contra hh
      have h₀ : 0 ≤ q := by exact_mod_cast (ht.trans ha.le : 0 ≤ (q:ℝ))
      apply hs'.not_ge
      exact iInf_le_of_le q (by rw [ite_eq_left ⟨h₀,hh⟩]; exact ENNReal.ofReal_le_ofReal hb.le)
    obtain ⟨y,hy,hh⟩ := hn
    refine ⟨y,hy,fun p hp => hh p ?_⟩
    rw [arrivals,raw_cut,accepted_through h] at hp
    rw [accepted_past h]
    exact ⟨hp.1,(show p.2 ≤ t from hp.2).trans_lt ha⟩
  · rintro ⟨y,hy,hh⟩
    obtain ⟨v,hv,he⟩ := future_quiet h z t
    rw [oldClock,lt_iInf_iff]
    refine ⟨ENNReal.ofReal v,(ENNReal.ofReal_lt_ofReal_iff (ht.trans_lt hv)).mpr hv,fun q => ?_⟩
    split
    · rename_i hq
      refine ENNReal.ofReal_le_ofReal (le_of_not_gt fun hl => hq.2 ⟨y,hy,?_⟩)
      intro p hp
      by_contra! hn
      have hx : coord p ∈ Icc (z-2) (z+1) := by
        constructor <;> linarith [hy.1,hy.2,abs_le.mp hn]
      rw [accepted_past h] at hp
      exact (hh p (by
        rw [arrivals,raw_cut,accepted_through h]
        have hs : p.2 < v := (show p.2 < q from hp.2).trans hl
        refine ⟨hp.1,show p.2 ≤ t from le_of_not_gt fun hu => ?_⟩
        obtain ⟨s,hs₁,hs₂⟩ := exists_between hs
        exact hu.not_ge (he s ⟨hu.trans hs₁,hs₂⟩ p hp.1 hx hs₁))).not_ge hn
    · exact le_top

theorem old_tail (z : ℝ) (ht : 0 ≤ t) :
    storm.real {ω | ENNReal.ofReal t < oldClock z ω} = (1+t) * F t := by
  rw [← scan_formula z ht]
  apply measureReal_congr
  filter_upwards [good,observed_cut t] with ω h he
  apply propext
  rw [old_path h z ht,he,raw_cut]
  exact (possible_iff (h.sub inter_subset_left)).symm

end RsaFormal.ForceFront.Rods
