import SoftShelteringPoissonRain.Pocket.Directions

/-! # Strict sealing on both radial bands for the guards near five quarters -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {a : Box} {r u : ℝ}

theorem narrow (h : Valid a) (hl : 6*gap a ≤ r) (hr : r ≤ 1/2) (b : ℝ) :
    ∃ j, euclid (orbit (origin a) r b) (layout a j) < 1 := by
  obtain ⟨i,hi⟩ := inner_sector h b
  refine ⟨inner i,?_⟩
  rw [xi,← sq_lt_sq₀ (euclid_nn _ _) zero_le_one,law_cos]
  have hs := h.small.1
  have hs' := h.small.2
  have hn : 0 ≤ r := by linarith
  have hm := mul_le_mul_of_nonneg_left hi (show 0 ≤ 2*r*(1+gap a) by positivity)
  nlinarith [mul_nonneg hn hs.le]

theorem wide_bound {b c : ℝ} (hr : r ∈ Icc (1/2:ℝ) (3/2))
    (hu : u ∈ Icc (1:ℝ) (4/3)) (he : 4/5 ≤ cos (b-c)) (o) :
    euclid (orbit o r b) (orbit o u c) < 1 := by
  have h₀ := RsaFormal.quad_dist_le_four_corners (c := 4/5) hr.1 hr.2 hu.1 hu.2
  norm_num at h₀
  have h₁ : 0 ≤ 2*r*u := by
    have h₂ : 0 < r := by linarith [hr.1]
    have h₃ : 0 < u := by linarith [hu.1]
    positivity
  rw [← sq_lt_sq₀ (euclid_nn _ _) zero_le_one,law_cos]
  linarith [mul_le_mul_of_nonneg_left he h₁]

theorem wide (h : Valid a) (hr : r ∈ Icc (1/2:ℝ) (3/2)) (b : ℝ) :
    ∃ j, euclid (orbit (origin a) r b) (layout a j) < 1 := by
  rcases six_sectors h b with ⟨i,hi⟩|⟨i,hi⟩
  · refine ⟨inner i,?_⟩
    rw [xi]
    exact wide_bound hr ⟨h.inner_band.1,by linarith [h.inner_band.2]⟩ hi _
  · refine ⟨outer i,?_⟩
    rw [yi]
    exact wide_bound hr ⟨by linarith [(h.outer_band i).1],by linarith [(h.outer_band i).2]⟩ hi _

theorem Valid.annulus (h : Valid a) {p : Point}
    (hl : 6*gap a ≤ euclid p (origin a)) (hr : euclid p (origin a) ≤ 3/2) :
    ∃ j, euclid p (layout a j) < 1 := by
  obtain ⟨b,he⟩ := orbit_exists (origin a) p
  rw [he]
  exact (le_total (euclid p (origin a)) (1/2)).elim (fun h' => narrow h hl h' b)
    fun h' => wide h ⟨h',hr⟩ b

/-- This single inequality provides a uniform way to recover both
circumcenter coordinates and the common inner radius. -/
theorem farthest (h : Valid a) (y : Point) :
    ∃ i, 1 + gap a + 9/20 * euclid y (origin a) ≤ euclid y (layout a (inner i)) := by
  obtain ⟨b,hb⟩ := orbit_exists (origin a) y
  obtain ⟨i,hi⟩ := inner_sector h (b+π)
  rw [show b+π-alpha a i = (b-alpha a i)+π by ring,cos_add_pi] at hi
  let r := euclid y (origin a)
  have hr : 0 ≤ r := euclid_nn _ _
  have hg := h.small.1
  refine ⟨i,?_⟩
  change 1 + gap a + 9/20*r ≤ _
  rw [← sq_le_sq₀ (by positivity) (euclid_nn _ _),xi]
  have h' : euclid y (orbit (origin a) (1+gap a) (alpha a i))^2 =
      r^2+(1+gap a)^2-2*r*(1+gap a)*cos (b-alpha a i) := by
    exact (congrArg (fun p => euclid p (orbit (origin a) (1+gap a) (alpha a i))^2) hb).trans
      (law_cos _ _ _ _ _)
  rw [h']
  nlinarith [mul_le_mul_of_nonneg_left hi (show 0 ≤ 2*r*(1+gap a) by positivity)]

end RsaFormal.ForceFront.Pocket
