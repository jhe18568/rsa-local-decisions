import SoftShelteringPoissonRain.Positive.Races
import SoftShelteringPoissonRain.Saturation.Packing

/-! # Deterministic Euclidean windows for arbitrary fixed pose domains -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

open Real

/-- Material reference point at the origin in body coordinates. -/
def reachBound (S : Scene) (d : ℝ) :=
  ∀ ⦃p q⦄, S.collide p q → euclid p.2 q.2 ≤ d

def around (z : Point) (r : ℝ) : Set Pose := Prod.snd ⁻¹' roundDisk z r

variable {z : Point} {r s d : ℝ} {Ω : Set Pose}

theorem around_meas (z : Point) (r : ℝ) : MeasurableSet (around z r) :=
  (disk_compact z r).measurableSet.preimage measurable_snd

theorem around_mono (h : r ≤ s) : around z r ⊆ around z s :=
  fun _ hp => le_trans hp h

theorem around_bounded (h : Turns Ω) (z : Point) (s : ℝ) :
    Bornology.IsBounded (Ω ∩ around z s) := by
  obtain ⟨b,hb⟩ := h
  exact (isCompact_Icc.isBounded.prod (disk_compact z s).isBounded).subset
    (show Ω ∩ around z s ⊆ Icc (-b) b ×ˢ roundDisk z s from
      fun p hp => ⟨abs_le.mp (hb p hp.1),hp.2⟩)

theorem around_mass (z : Point) (hr : 0 ≤ r) :
    poseMeasure (around z r) = ENNReal.ofReal (π*r^2) := by
  have he : around z r = univ ×ˢ roundDisk z r := by ext; simp [around]
  rw [he,poseMeasure,Measure.prod_prod,measure_univ,one_mul,disk_mass _ hr]

theorem around_real (z : Point) (hr : 0 ≤ r) :
    poseMeasure.real (around z r) = π*r^2 := by
  rw [measureReal_def,around_mass _ hr,ENNReal.toReal_ofReal (by positivity)]

theorem around_finite (z : Point) (hr : 0 ≤ r) :
    poseMeasure (around z r) ≠ ⊤ := (around_mass z hr).trans_ne ENNReal.ofReal_ne_top

def span (r d : ℝ) (j : ℕ) := r + 2*j*d

def bandAt (Ω : Set Pose) (z : Point) (r d : ℝ) : ℕ → Set Pose
  | 0 => Ω ∩ around z r
  | j+1 => Ω ∩ (around z (span r d (j+1)) \ around z (span r d j))

theorem band_meas (h : MeasurableSet Ω) (z : Point) (r d : ℝ) :
    ∀ j, MeasurableSet (bandAt Ω z r d j)
  | 0 => h.inter (around_meas z r)
  | _+1 => h.inter ((around_meas _ _).diff (around_meas _ _))

theorem band_bounded (h : Turns Ω) (z : Point) (r d : ℝ) :
    ∀ j, Bornology.IsBounded (bandAt Ω z r d j)
  | 0 => around_bounded h z r
  | _+1 => (around_bounded h z _).subset fun _ hp => ⟨hp.1,hp.2.1⟩

def speed (r d : ℝ) := π * max (r^2/2) (max (2*d*r) (8*d^2))

theorem speed_nonneg (r d : ℝ) : 0 ≤ speed r d :=
  mul_nonneg pi_pos.le (le_max_of_le_left (by positivity))

theorem band_rate (Ω : Set Pose) (z : Point) (hr : 0 ≤ r) (hd : 0 ≤ d) (i : ℕ) :
    poseMeasure.real (bandAt Ω z r d i) ≤ speed r d * (i+2:ℝ) := by
  unfold speed
  let k := max (r^2/2) (max (2*d*r) (8*d^2))
  have hk : r^2/2 ≤ k := le_max_left _ _
  have h₁ : 2*d*r ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : 8*d^2 ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  rw [mul_assoc]
  cases i with
  | zero =>
    refine (measureReal_mono (show bandAt Ω z r d 0 ⊆ around z r from inter_subset_right)
      (around_finite z hr)).trans ?_
    rw [around_real _ hr,Nat.cast_zero,zero_add]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by norm_num : (0:ℝ)<2)).mp hk) pi_pos.le
  | succ j =>
    let a := span r d j
    let b := span r d (j+1)
    have ha : 0 ≤ a := by unfold a span; positivity
    have hab : a ≤ b := by unfold a b span; push_cast; linarith
    refine (measureReal_mono (show bandAt Ω z r d (j+1) ⊆ around z b \ around z a
      from inter_subset_right) (measure_ne_top_of_subset sdiff_subset (around_finite z (ha.trans hab)))).trans ?_
    rw [measureReal_sdiff (μ := poseMeasure) (around_mono (z := z) hab) (around_meas z a) (around_finite z (ha.trans hab)),
      around_real z ha,around_real z (ha.trans hab),← mul_sub]
    apply mul_le_mul_of_nonneg_left _ pi_pos.le
    change b ^ 2 - a ^ 2 ≤ k * (↑(j+1) + 2)
    unfold b a span
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg j : (0:ℝ) ≤ j)]

end RsaFormal.ForceFront.Positive
