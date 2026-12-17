import SoftShelteringPoissonRain.Rods.HalfCompensation

/-! # An independent determination of the full-line void law via the two half-lines -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real


open SoftSheltering.Extensions
open scoped Topology
variable {a b t : ℝ}

theorem half_anti : Antitone (half 1) := by
  intro s t hst
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [good] with ω h he
  have h' : Good (raw ω ∩ leftSideᶜ) := h.sub inter_subset_left
  exact (silent_iff h').mpr (fun p hp ht => (silent_iff h').mp he p hp (ht.trans_le hst))

theorem half_zero : half 1 0 = 1 := by
  have h := half_compensation (show (0:ℝ) ≤ 0 from le_rfl)
  rw [intervalIntegral.integral_same] at h
  exact (sub_eq_zero.mp h).symm

theorem half_all (t) :
    half 1 t = 1 - ∫ s in (0:ℝ)..max 0 t, half 1 s * kernel s := by
  have he : half 1 t = half 1 (max 0 t) := by
    rcases le_total 0 t with h|h
    · rw [max_eq_right h]
    · rw [max_eq_left h,half_zero]
      exact le_antisymm measureReal_le_one (half_zero.symm.trans_le (half_anti h))
  linarith only [he,half_compensation (le_max_left 0 t)]

theorem half_cont : Continuous (half 1) := by
  rw [show half 1 = _ from funext half_all]
  exact continuous_const.sub ((intervalIntegral.continuous_primitive
    (fun _ _ => half_anti.intervalIntegrable.mul_continuousOn kernel_cont.continuousOn)
      0).comp (continuous_const.max continuous_id))

theorem half_primitive (t : ℝ) :
    HasDerivAt (fun u => 1 - ∫ s in (0:ℝ)..u, half 1 s * kernel s) (-(half 1 t * kernel t)) t := by
  have hh : Continuous (fun s => half 1 s * kernel s) := half_cont.mul kernel_cont
  exact (intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable 0 t)
    (hh.stronglyMeasurableAtFilter _ _) hh.continuousAt).const_sub 1

theorem half_deriv (ht : 0 < t) :
    HasDerivAt (half 1) (-(half 1 t * kernel t)) t := by
  refine (half_primitive t).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with u hu
  rw [half_all,max_eq_right hu.le]

theorem half_right_deriv :
    HasDerivWithinAt (half 1) (-1) (Ici 0) 0 := by
  have h := (half_primitive 0).hasDerivWithinAt (s := Ici 0)
  rw [half_zero,show kernel 0 = 1 by simp [kernel],mul_one] at h
  apply h.congr_of_mem _ (show (0:ℝ) ∈ Ici 0 by simp)
  intro u hu
  rw [half_all,max_eq_right hu]

theorem half_formula (ht : 0 ≤ t) : half 1 t = exp (-stripRenyiD t) := by
  let f := fun x => half 1 x * exp (stripRenyiD x)
  have hc : Continuous f := half_cont.mul stripRenyiD_continuous.rexp
  have he (u) (hu : u ∈ Ioo 0 t) : HasDerivAt f 0 u := by
    have hd : HasDerivAt stripRenyiD (kernel u) u := by
      rw [kernel_value hu.1]
      apply intervalIntegral.integral_hasDerivAt_right (stripDInterval _ _)
      · exact (by fun_prop : Measurable (fun x : ℝ =>
          (1-exp (-x))/x)).stronglyMeasurable.stronglyMeasurableAtFilter
      · exact (continuousAt_const.sub (continuousAt_id.neg.rexp)).div continuousAt_id hu.1.ne'
    convert (half_deriv hu.1).fun_mul hd.exp using 1
    ring
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := fun _ => 0)
    ht hc.continuousOn he intervalIntegrable_const
  rw [intervalIntegral.integral_zero,eq_comm,sub_eq_zero,
    show f 0 = 1 by simp [f,half_zero,stripRenyiD]] at hh
  rw [exp_neg,← one_div,eq_div_iff (exp_pos _).ne']
  exact hh

theorem half_square (ht : 0 ≤ t) : half 1 t ^ 2 = F t := by
  rw [half_formula ht,F,sq,← exp_add]
  congr 1
  ring

theorem half_law (ht : 0 ≤ t) :
    half 1 0 = 1 ∧ half 1 t ^ 2 = F t ∧
    ∀ s : ℝ, 0 ≤ s → storm.real (halfClosed (1+s) t) = exp (-(s*t)) * half 1 t :=
  ⟨half_zero,half_square ht,fun _ hs => (half_mass _ _).trans (half_extension hs ht)⟩

/-- The same formula as the full-line hierarchy, from a separate spatial
argument and a one-dimensional ODE, with no appeal to that hierarchy. -/
theorem half_void_law (hab : a+2 ≤ b) (ht : 0 ≤ t) :
    Q a b t = exp (-((b-a-2)*t)) * F t := by
  have he := move_Q (-1) (1+(b-a-2)) t (a+1)
  rw [show -1+(a+1) = a by ring,show 1+(b-a-2)+(a+1) = b by ring] at he
  rw [he,half_factor (by linarith),half_extension (by linarith) ht,← half_square ht,sq]
  ring

end RsaFormal.ForceFront.Rods
