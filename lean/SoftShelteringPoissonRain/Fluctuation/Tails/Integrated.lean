import SoftShelteringPoissonRain.Fluctuation.Tails.Kernel

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Grid

variable {S : Scene} {d t : ℝ} {m j : ℕ} {h : Point}

def tail (S : Scene) (T : ℝ≥0∞) (d : ℝ) (m : ℕ) :=
  ∫ h in exterior d m, |kernel S T h|

theorem cover_poses (hd : 0 < d) (hr : enclosing S (d/2)) (z) :
    ground S plane z ⊆ poses z d := by simpa [cell] using cover_cell hd hr z

theorem finite_pointwise (hd : 0 < d) (hr : enclosing S (d/2))
    (ht : 0 ≤ t) (hh : h ∈ exterior d j) :
    |kernel S (ENNReal.ofReal t) h| ≤ finiteRate (d^2*t) j :=
  finite_far hd hr (ground_meas S plane_meas _) (ground_meas S plane_meas _)
    (cover_poses hd hr _) (cover_poses hd hr _) (far_iff.mp hh).le ht

theorem all_pointwise (hd : 0 < d) (hr : enclosing S (d/2))
    (hm : start S d t m) (hj : m ≤ j) (hh : h ∈ exterior d j) (T) :
    |kernel S T h| ≤ decayRate j :=
  (all_far hd hr (ground_meas S plane_meas _) (ground_meas S plane_meas _)
    (cover_poses hd hr _) (cover_poses hd hr _) (far_iff.mp hh).le hm.1
      (hm.more hj).2.2.1 T).trans (combined_le (hm.more hj))

theorem eq76 (hd : 0 < d) (hr : enclosing S (d/2)) (ht : 0 ≤ t) (m : ℕ) :
    Integrable (kernel S (ENNReal.ofReal t)) ∧ tail S (ENNReal.ofReal t) d m ≤ d^2*tail76 (d^2*t) m :=
  sum_tail hd (kernel_meas _ _) (kernel_abs _ _) (finite_series (by positivity) m)
    (finite_nonneg (by positivity)) (fun _ _ _ hh => finite_pointwise hd hr ht hh)

theorem disk76 (hs : S.K = Disk.K) :
    (∫ h in {h | (65:ℝ) < dist (0:Point) h}, |kernel S 1 h|) < 973/100000000 := by
  have he := (eq76 (S := S) (d := 1) (by norm_num)
    (by simpa using Round.inside hs) (t := 1) (by norm_num) 16).2
  have ha : {h | (65:ℝ) < dist (0:Point) h} = exterior 1 16 := by
    ext; rw [far_iff]; norm_num [radius]
  rw [ha]
  simp only [ENNReal.ofReal_one,one_pow,one_mul] at he
  exact he.trans_lt disk_check

theorem eq77 (hd : 0 < d) (hr : enclosing S (d/2)) (hm : start S d t m) (T : ℝ≥0∞) :
    Integrable (kernel S T) ∧ tail S T d m ≤ d^2*R m :=
  sum_tail hd (kernel_meas _ _) (kernel_abs _ _) (R_series m)
    rate_nonneg (fun _ hj _ hh => all_pointwise hd hr hm hj hh T)

theorem kernel_integrable (S : Scene) (T) : Integrable (kernel S T) := by
  obtain ⟨r,hr,he⟩ := exists_radius S
  have hr' : enclosing S (2*r/2) := by rwa [mul_div_cancel_left₀ _ (by norm_num)]
  obtain ⟨t,m,hm⟩ := start_exists (by positivity) hr'
  exact (eq77 (by positivity) hr' hm T).1

/-- For a fixed shape the truncation radius works simultaneously over all
times. No uniformity over arbitrary shapes is used here. -/
theorem uniform_tail (hd : 0 < d) (hr : enclosing S (d/2)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ T, tail S T d m < ε := by
  obtain ⟨t,m,hm⟩ := start_exists hd hr
  have h := R_limit.const_mul (d^2)
  rw [mul_zero] at h
  filter_upwards [eventually_ge_atTop m,h.eventually (gt_mem_nhds he)] with j hj he T
  exact (eq77 hd hr (hm.more hj) T).2.trans_lt he

end RsaFormal.ForceFront.Fluctuation
