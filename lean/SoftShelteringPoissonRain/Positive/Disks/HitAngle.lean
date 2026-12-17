import SoftShelteringPoissonRain.Positive.Disks.Radial

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Round
open Real Disk

def secondDensity (r : ℝ) :=
  ENNReal.ofReal (1 / (4*π + protrude 2 r) * (1 / (π - overlap r) - 1 / π))

def integral67 :=
  ENNReal.ofReal (π/4) * (ENNReal.ofReal (2*π) *
    ∫⁻ r in Ioo (1:ℝ) 2, ENNReal.ofReal r * secondDensity r)

theorem positive_polar (p : Pose) :
    radialHit p = ENNReal.ofReal (2*π) * ∫⁻ r in Ioo (1:ℝ) 2, ENNReal.ofReal r * secondDensity r := by
  rw [radialHit,polar_on zero_le_one (annulus_meas p) (shell_mem p.2 1 2)
    0 (rootPositive_meas p)]
  have he (θ r : ℝ) :
      (∫⁻ u in sector, ENNReal.ofReal r *
        ENNReal.ofReal (1 / U p (θ,orbit p.2 r (0+u)) *
          (1 / (π - lens p (θ,orbit p.2 r (0+u))) - 1 / π))) =
      ENNReal.ofReal (2*π) * (ENNReal.ofReal r * secondDensity r) := by
    simp only [overlap_eq,U,protrude_eq,secondDensity]
    rw [setLIntegral_const,sector_mass,mul_comm]
  simp_rw [he]
  rw [lintegral_const,measure_univ,mul_one,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem eq67 {S : Scene} (h : S.K = K) (z : Point) :
    secondHit S z = ENNReal.ofReal (1/4) + integral67 := by
  rw [positive_cartesian h]
  simp_rw [positive_polar]
  rw [setLIntegral_const,ball_mass _ (by norm_num),show π*(1/2)^2 = π/4 by ring]
  exact congrArg (_ + ·) (mul_comm _ _)

end Round

end RsaFormal.ForceFront.Positive
