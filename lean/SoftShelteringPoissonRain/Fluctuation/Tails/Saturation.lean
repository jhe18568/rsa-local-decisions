import SoftShelteringPoissonRain.Fluctuation.Tails.Integrated

/-! # A single target, a pair and their covariance as physical time tends to infinity -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

variable {S : Scene} {Ω C D : Set Pose}

theorem hit_increasing (S : Scene) (Ω C) : Monotone fun t : ℝ => hitEvent S Ω C (ENNReal.ofReal t) := by
  intro t s h ω
  rintro ⟨p,hp,hc,ht⟩
  exact ⟨p,hp,hc,lt_of_lt_of_le ht (ENNReal.ofReal_le_ofReal h)⟩

theorem full_hit (S : Scene) (Ω C) :
    (⋃ t : ℝ, hitEvent S Ω C (ENNReal.ofReal t)) = hitEvent S Ω C ⊤ := by
  ext ω; rw [mem_iUnion]
  constructor
  · rintro ⟨t,p,hp,hc,_⟩
    exact ⟨p,hp,hc,ENNReal.ofReal_lt_top⟩
  · rintro ⟨p,hp,hc,_⟩
    have ht : 0 < max p.2 0 + 1 := by linarith [le_max_right p.2 0]
    exact ⟨_,p,hp,hc,(ENNReal.ofReal_lt_ofReal_iff ht).mpr (by linarith [le_max_left p.2 0])⟩

theorem hit_limit (S : Scene) (Ω C) :
    Tendsto (fun t => hitProb S Ω C (ENNReal.ofReal t)) atTop (nhds (hitProb S Ω C ⊤)) := by
  have he := tendsto_measure_iUnion_atTop (μ := storm) (hit_increasing S Ω C)
  rw [full_hit] at he
  exact (ENNReal.tendsto_toReal (measure_ne_top storm _)).comp he

theorem empty_limit (S : Scene) (ho : MeasurableSet Ω) (hc : MeasurableSet C) :
    Tendsto (fun t => emptyProb S Ω C (ENNReal.ofReal t)) atTop (nhds (emptyProb S Ω C ⊤)) := by
  have he (T) : emptyProb S Ω C T = 1 - hitProb S Ω C T := by
    linarith only [prob_sum S ho hc T]
  simp_rw [he]
  exact tendsto_const_nhds.sub (hit_limit _ _ _)

theorem K_limit (S : Scene) (ho : MeasurableSet Ω) (hc : MeasurableSet C)
    (hd : MeasurableSet D) :
    Tendsto (fun t => K S Ω C D (ENNReal.ofReal t)) atTop (nhds (K S Ω C D ⊤)) := by
  simp_rw [union_formula S ho hc hd]
  exact (empty_limit S ho (hc.union hd)).sub ((empty_limit S ho hc).mul (empty_limit S ho hd))

theorem kernel_limit (S : Scene) (h) :
    Tendsto (fun t => kernel S (ENNReal.ofReal t) h) atTop (nhds (kernel S ⊤ h)) :=
  K_limit S plane_meas (ground_meas _ plane_meas _) (ground_meas _ plane_meas _)

theorem theta_limit (S : Scene) :
    Tendsto (fun t => theta S (ENNReal.ofReal t)) atTop (nhds (theta S ⊤)) :=
  hit_limit _ _ _

end RsaFormal.ForceFront.Fluctuation
