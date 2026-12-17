import SoftShelteringPoissonRain.DiskDecision.Anchors

/-! # Two heavy anchors control projections even at a flat limit -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {p q x : Point} {r s : ℝ} {a : Triple} {w : Weights}

theorem dot_self (x : Point) : dot x x = len x ^ 2 := (len_sq _).symm

theorem Support.lengths (h : Support p r a w) (i) : len (a i - p) = r := by
  rw [len_sub,euclid_sym,h.radial]

theorem Support.balance (h : Support p r a w) (v : Point) :
    ∑ i, w i * dot (a i - p) v = 0 := by
  have he : (∑ i, w i • (a i-p)) = 0 := by
    simp only [smul_sub,Finset.sum_sub_distrib,h.center,← Finset.sum_smul,h.mass,one_smul,sub_self]
  let f : Point →ₗ[ℝ] ℝ := {
    toFun := fun x => dot x v
    map_add' := by intros; simp [dot]; ring
    map_smul' := by intros; simp [dot]; ring }
  have hh := congrArg f he
  simp only [map_sum,map_smul,map_zero,smul_eq_mul] at hh
  exact hh

theorem Support.single (h : Support p r a w) (v : Point) (M : ℝ)
    (hm : ∀ i, -M ≤ dot (a i-p) v) (i : Fin 3) :
    w i * (M + dot (a i-p) v) ≤ M := by
  have he : (∑ j, w j * (M + dot (a j-p) v)) = M := by
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,h.mass,h.balance,one_mul,add_zero]
  exact (Finset.single_le_sum (f := fun j => w j * (M+dot (a j-p) v))
    (fun j _ => mul_nonneg (h.nn j) (by linarith [hm j])) (Finset.mem_univ i)).trans_eq he

theorem Support.half (h : Support p r a w) (hr : 0 < r) (i : Fin 3) : w i ≤ 1/2 := by
  have hn (j) : -(r^2) ≤ dot (a j-p) (a i-p) := by
    have he := dot_bound (a j-p) (a i-p)
    rw [h.lengths,h.lengths,← sq] at he
    exact (abs_le.mp he).1
  have hh := h.single (a i-p) (r^2) hn i
  rw [dot_self,h.lengths] at hh
  exact (mul_le_mul_iff_left₀ (sq_pos_of_pos hr)).mp (by linarith)

def heavy (w : Weights) (i : Fin 3) := 1/4 ≤ w i

theorem Support.two (h : Support p r a w) (hr : 0 < r) :
    ∃ i j, i ≠ j ∧ heavy w i ∧ heavy w j := by
  have hm := h.mass
  rw [Fin.sum_univ_three] at hm
  have ho := h.half hr
  by_cases h₀ : 1/4 ≤ w 0
  · by_cases h₁ : 1/4 ≤ w 1
    · exact ⟨0,1,by decide,h₀,h₁⟩
    · exact ⟨0,2,by decide,h₀,show 1/4 ≤ w 2 by linarith [ho 0]⟩
  · exact ⟨1,2,by decide,show 1/4 ≤ w 1 by linarith [ho 2],
      show 1/4 ≤ w 2 by linarith [ho 1]⟩

theorem Support.projection (h : Support p r a w) {M : ℝ} {v : Point}
    (hm : ∀ i, dot (a i-p) v ≤ M) : 0 ≤ M ∧
      ∀ i, heavy w i → |dot (a i-p) v| ≤ 3*M := by
  have hz := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (hm i) (h.nn i))
  rw [h.balance,← Finset.sum_mul,h.mass,one_mul] at hz
  refine ⟨hz,fun i hi => abs_le.mpr ⟨?_,by linarith [hm i]⟩⟩
  have he (x) : dot x (-v) = -dot x v := by simp [dot]; ring
  have hh := h.single (-v) M (fun j => by rw [he]; linarith [hm j]) i
  rw [he] at hh
  have hl := mul_le_mul_of_nonneg_right (show (1:ℝ)/4 ≤ w i from hi)
    (show 0 ≤ M + -dot (a i-p) v by linarith [hm i])
  linarith

theorem cosine_rule (x p q : Point) :
    2*dot (x-p) (q-p) = euclid p x^2 + euclid p q^2 - euclid q x^2 := by
  simp [dot,euclid_sq]; ring

theorem Support.other (h : Support p r a w) (he : ∀ i, s ≤ euclid q (a i)) (hs : 0 ≤ s) :
    s^2 ≤ r^2 + euclid p q^2 ∧ ∀ i, heavy w i →
      |dot (a i-p) (q-p)| ≤ 3*((r^2+euclid p q^2-s^2)/2) := by
  have hu (i) : dot (a i-p) (q-p) ≤ (r^2+euclid p q^2-s^2)/2 := by
    have hf := cosine_rule (a i) p q
    rw [h.radial] at hf
    linarith only [hf,pow_le_pow_left₀ hs (he i) 2]
  exact ⟨by linarith [(h.projection hu).1],(h.projection hu).2⟩

/-- Signed height times chord length. This choice eliminates a square
root from the smooth measurements used for coalescing triangles. -/
def altitude (p a b : Point) := det (a-p) (b-p)

theorem det_projection (u v x : Point) :
    |det u v| * len x ≤ |dot u x| * len v + |dot v x| * len u := by
  have he : det u v • x = dot v x • turn u - dot u x • turn v := by
    ext <;> simp [det,dot,turn] <;> ring
  have ht (a) : len (turn a) = len a := by
    rw [← sq_eq_sq₀ (len_nn _) (len_nn _),len_sq,len_sq]
    simp [turn,dot]; ring
  rw [← len_smul,he,len_sub,add_comm]
  have h := euclid_tri (dot v x • turn u) 0 (dot u x • turn v)
  rw [euclid_sym 0] at h
  simpa only [← show ∀ z : Point, len z = euclid z 0 from fun _ => rfl,
    len_smul,ht] using h

theorem Support.thin (h : Support p r a w) {M : ℝ} {v : Point}
    (hr : r ≤ 2) (hm : ∀ i, dot (a i-p) v ≤ M) {i j} (hi : heavy w i) (hj : heavy w j) :
    |altitude p (a i) (a j)| * len v ≤ 12*M := by
  obtain ⟨hz,hu⟩ := h.projection hm
  have hf := det_projection (a i-p) (a j-p) v
  rw [h.lengths,h.lengths] at hf
  refine hf.trans ?_
  have hn : 0 ≤ r := (len_nn _).trans_eq (h.lengths i)
  linarith only [mul_le_mul (hu i hi) hr hn (by positivity),
    mul_le_mul (hu j hj) hr hn (by positivity)]

end RsaFormal.ForceFront.DiskDecision
