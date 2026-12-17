import SoftShelteringPoissonRain.Saturation.Fixed

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

namespace Zone
variable {S : Scene} (Z : Zone S) {Y U : State} {n : ℕ}

variable {Ω : Set Pose} {t : ℝ}

theorem fate (hΩ : MeasurableSet Ω) (he : Z.Encloses Ω) (ht : 0 ≤ t) :
    ∀ᵐ x ∂old Ω t, Z.Fate (seen S (raw x)) (Z.chance Ω t (positions S (raw x))) := by
  filter_upwards [old_regular S hΩ t,old_support Ω t] with x hx hs
  exact Z.fixed_fate hΩ he ht hs hx

def sure (Y : State) := event Z.I Y + event Z.G Y
def fixed (Y : State) := event Z.I Y + event Z.L Y

theorem units : UnitTest Z.sure ∧ UnitTest Z.fixed := by
  have hi := event_unit Z.I_meas
  have hg := event_unit Z.G_meas
  have hl := event_unit Z.L_meas
  have ha := event_unit Z.A_meas
  constructor
  · refine ⟨hi.1.add hg.1,fun Y => ⟨add_nonneg (hi.2 _).1 (hg.2 _).1,?_⟩⟩
    unfold sure
    linarith only [Z.sum_one Y,(hl.2 Y).1,(ha.2 Y).1]
  · refine ⟨hi.1.add hl.1,fun Y => ⟨add_nonneg (hi.2 _).1 (hl.2 _).1,?_⟩⟩
    unfold fixed
    linarith only [Z.sum_one Y,(hg.2 Y).1,(ha.2 Y).1]

theorem Fate.bounds {Z : Zone S} {p : ℝ} (h : Z.Fate Y p) (hp : p ∈ Icc (0:ℝ) 1) :
    event Z.G Y ≤ p ∧ p ≤ 1 - Z.fixed Y := by
  constructor
  · by_cases hg : Y ∈ Z.G
    · rw [event,indicator_of_mem hg,h.2.1.mp hg]; exact le_rfl
    · rw [event,indicator_of_notMem hg]; exact hp.1
  · by_cases hv : Z.v Y = 0
    · rw [h.1.mpr hv]
      exact sub_nonneg.mpr (Z.units.2.2 Y).2
    · have hi : Y ∉ Z.I := fun h' => hv (Z.hit_closed h')
      have hl : Y ∉ Z.L := fun h' => hv h'.2
      rw [fixed,event,event,indicator_of_notMem hi,indicator_of_notMem hl,zero_add,sub_zero]
      exact hp.2

theorem now_sure (Ω : Set Pose) (t : ℝ) :
    now S Ω t Z.sure = Z.θ Ω t + now S Ω t (event Z.G) :=
  integral_add (read_int S _ (event_unit Z.I_meas)) (read_int S _ (event_unit Z.G_meas))

theorem now_fixed (Ω : Set Pose) (t : ℝ) :
    now S Ω t Z.fixed = Z.θ Ω t + now S Ω t (event Z.L) :=
  integral_add (read_int S _ (event_unit Z.I_meas)) (read_int S _ (event_unit Z.L_meas))

theorem actual_bounds (hΩ : MeasurableSet Ω) (he : Z.Encloses Ω) (ht : 0 ≤ t) :
    now S Ω t Z.sure ≤ Z.terminal Ω ∧
    Z.terminal Ω ≤ 1 - now S Ω t (event Z.L) ∧
    now S Ω t (event Z.G) ≤ Z.terminal Ω - Z.θ Ω t ∧
    Z.terminal Ω - Z.θ Ω t ≤ 1 - now S Ω t Z.fixed := by
  have h := Z.fate hΩ he ht
  have hl : now S Ω t (event Z.G) ≤ Z.terminal Ω - Z.θ Ω t := by
    rw [Z.increment hΩ t]
    exact integral_mono_ae (read_int _ _ (event_unit Z.G_meas)) (Z.chance_int _ _)
      (h.mono fun x hx => (hx.bounds (Z.chance_bounds _ _ _)).1)
  have hu : Z.terminal Ω - Z.θ Ω t ≤ 1 - now S Ω t Z.fixed := by
    rw [Z.increment hΩ t]
    have hc : (1:ℝ) = ∫ _ : Sample, (1:ℝ) ∂old Ω t := by simp
    rw [hc,now,expect,← integral_sub (integrable_const _) (read_int S _ Z.units.2)]
    exact integral_mono_ae (Z.chance_int _ _) ((integrable_const _).sub (read_int _ _ Z.units.2))
      (h.mono fun _ hx => (hx.bounds (Z.chance_bounds _ _ _)).2)
  exact ⟨by rw [Z.now_sure]; linarith only [hl],
    by linarith only [hu,Z.now_fixed Ω t],hl,hu⟩

end Zone
end RsaFormal.ForceFront.Saturation
