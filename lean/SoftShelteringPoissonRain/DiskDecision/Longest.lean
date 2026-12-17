import SoftShelteringPoissonRain.DiskDecision.AtPeak

/-! # Ordinary distance to the longest chord and the unnormalised determinant test -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


def chordHeight (p a b : Point) := euclid p ((1/2:ℝ) • (a+b))

theorem mid_square (p a b : Point) : chordHeight p a b ^ 2 + euclid b a ^ 2/4 =
    (euclid p a ^ 2 + euclid p b ^ 2)/2 := by
  simp only [chordHeight,euclid_sq,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
    smul_eq_mul]
  ring

variable {p : Point} {a : Triple} {w : Weights} {r u : ℝ}

theorem det_height {x y : Point} (he : euclid p x = euclid p y) :
    |altitude p x y| = euclid y x * chordHeight p x y := by
  have hs : 0 ≤ chordHeight p x y := euclid_nn _ _
  rw [← sq_eq_sq₀ (abs_nonneg _) (mul_nonneg (euclid_nn _ _) hs),sq_abs,mul_pow]
  have hh := mid_square p x y
  rw [← he] at hh
  linarith only [chord_norm he,congrArg (fun t => euclid y x^2*t) hh]

def longest (a : Triple) (i j : Fin 3) :=
  i ≠ j ∧ ∀ k l, euclid (a l) (a k) ≤ euclid (a j) (a i)

/-- This condition can be tested without choosing between ties. -/
def thinAt (u : ℝ) (a : Triple) :=
  ∃ i j, i ≠ j ∧ chordHeight (centerOf a) (a i) (a j) ≤ u

theorem Support.has_longest (h : Support p r a w) : ∃ i j, longest a i j := by
  obtain ⟨⟨i,j⟩,_,he⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3 × Fin 3))
    (fun e => euclid (a e.2) (a e.1)) Finset.univ_nonempty
  have hu (k l) := he (k,l) (Finset.mem_univ _)
  refine ⟨i,j,?_,hu⟩
  rintro rfl
  have ht : 1 ≤ euclid (a i) (a i) :=
    (h.sep 1 0 (by decide)).trans (hu 0 1)
  rw [zero_dist] at ht
  norm_num at ht

theorem Support.longest_iff (h : Support p r a w) {i j} (hd : longest a i j) :
    thinAt u a ↔ chordHeight p (a i) (a j) ≤ u := by
  unfold thinAt
  rw [h.centerOf_eq]
  refine ⟨?_,fun hh => ⟨_,_,hd.1,hh⟩⟩
  rintro ⟨k,l,_,hk⟩
  apply le_trans _ hk
  rw [← sq_le_sq₀ (show 0 ≤ chordHeight p (a i) (a j) from euclid_nn _ _)
    (show 0 ≤ chordHeight p (a k) (a l) from euclid_nn _ _)]
  have ha := mid_square p (a i) (a j)
  have hb := mid_square p (a k) (a l)
  rw [h.radial,h.radial] at ha hb
  linarith only [ha,hb,pow_le_pow_left₀ (euclid_nn _ _) (hd.2 k l) 2]

theorem Support.det_le (h : Support p r a w) (hr : r ≤ 5/4) (hu : thinAt u a) :
    ∃ i j, i ≠ j ∧ |altitude p (a i) (a j)| ≤ 3*u := by
  obtain ⟨i,j,hij⟩ := h.has_longest
  have he := (h.longest_iff hij).mp hu
  refine ⟨i,j,hij.1,?_⟩
  rw [det_height ((h.radial i).trans (h.radial j).symm)]
  exact mul_le_mul (h.chord_length hr i j) he (euclid_nn _ _) (by norm_num)

theorem thinAt_meas (u) : Measurable (thinAt u) := by
  refine Measurable.exists fun i => Measurable.exists fun j => measurable_const.and ?_
  have hm : Measurable (fun a : Triple => (1/2:ℝ) • (a i+a j)) := by fun_prop
  exact (measurableSet_le (euclid_meas centerOf_meas hm) measurable_const).mem

end RsaFormal.ForceFront.DiskDecision
