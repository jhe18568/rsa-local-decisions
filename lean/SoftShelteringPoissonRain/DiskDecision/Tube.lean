import SoftShelteringPoissonRain.DiskDecision.Weights

/-! # An explicit initial tube pays for a long thin hole -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {p x z : Point} {X : Sky} {h K t : ℝ}

def clearance (z : Point) (X : Sky) (x : Point) (r : ℝ) :=
  ∀ q ∈ positions (arena z) X, r ≤ euclid x q.2

def mass (z : Point) (X : Sky) := poseMeasure.real (field z X)

theorem field_finite (z X) : poseMeasure (field z X) ≠ ⊤ :=
  measure_ne_top_of_subset sdiff_subset ((ball_mass z (by norm_num)).trans_ne ENNReal.ofReal_ne_top)

theorem inner_ball (hh : h ∈ Ioc (0:ℝ) (1/4)) (hp : euclid p z ≤ 5)
    (ha : clearance z X p (1+h/2)) : ball p (h/4) ⊆ field z X := by
  intro q hq
  refine ⟨⟨hq.1,(euclid_tri _ p _).trans_lt (by linarith [hq.2,hh.2])⟩,?_⟩
  rintro ⟨u,hu,hc⟩
  have h := euclid_tri p q.2 u.2
  rw [euclid_sym p q.2] at h
  linarith [ha _ hu,hq.2,(Disk.collision (S := arena z) rfl _ _).mp hc,hh.1]

theorem bulk_area (hh : h ∈ Ioc (0:ℝ) (1/4)) (hp : euclid p z ≤ 5)
    (ha : clearance z X p (1+h)) : π/16*h^2 ≤ mass z X := by
  have hB := inner_ball hh hp (X := X) (fun q hq => by linarith [ha q hq,hh.1])
  refine le_trans ?_ (measureReal_mono hB (field_finite _ _))
  rw [ball_real _ (by linarith [hh.1])]
  exact le_of_eq (by ring)

def portion (K : ℝ) := 1 / (8*(K^2+1))

theorem portion_pos (K) : 0 < portion K := by unfold portion; positivity

theorem portion_small (K) : portion K ≤ 1/8 := by
  unfold portion
  gcongr
  nlinarith [sq_nonneg K]

theorem portion_budget (ht : t ∈ Icc 0 (portion K)) : t*K^2 ≤ 1/8 := by
  have he : t ≤ 1 / (8*(K^2+1)) := ht.2
  rw [le_div_iff₀ (by positivity)] at he
  linarith [ht.1]

theorem tube_clearance (hh : h ∈ Ioc (0:ℝ) (1/4)) (hp : clearance z X p (1+h))
    (hx : strict z X x) (hl : euclid p x^2 ≤ K^2*h) (ht : t ∈ Icc 0 (portion K)) :
    clearance z X (blend p x t) (1+h/2) := by
  intro q hq
  have hp' := pow_le_pow_left₀ (by linarith [hh.1] : 0 ≤ 1+h) (hp _ hq) 2
  have hx' := pow_le_pow_left₀ zero_le_one (hx _ hq).le 2
  have h₀ := ht.1
  have h₁ := ht.2.trans (portion_small _)
  have h₂ : 0 ≤ 1-t := by linarith
  have h₃ : t*(1-t)*euclid p x^2 ≤ h/8 := calc
    _ ≤ t * euclid p x^2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    _ ≤ t*(K^2*h) := mul_le_mul_of_nonneg_left hl h₀
    _ ≤ h/8 := by linarith [mul_le_mul_of_nonneg_right (portion_budget ht) hh.1.le]
  rw [← sq_le_sq₀ (by linarith [hh.1]) (euclid_nn _ _),blend_sq]
  linarith only [mul_le_mul_of_nonneg_left hp' h₂,mul_le_mul_of_nonneg_left hx' h₀,h₃,
    mul_le_mul_of_nonneg_right h₁ (by have := hh.1; positivity : 0 ≤ 2*h+h^2),hh.1,sq_nonneg h]

theorem tube_ball (hh : h ∈ Ioc (0:ℝ) (1/4)) (hp : clearance z X p (1+h))
    (hx : strict z X x) (hl : euclid p x^2 ≤ K^2*h) (ht : t ∈ Icc 0 (portion K))
    (hz : euclid p z ≤ 4) (hm : euclid p x ≤ 1) :
    ball (blend p x t) (h/4) ⊆ field z X := by
  apply inner_ball hh _ (tube_clearance hh hp hx hl ht)
  apply (euclid_tri _ p _).trans
  rw [blend_length _ _ ht.1,euclid_sym x p]
  linarith [mul_le_mul_of_nonneg_left hm ht.1,ht.2.trans (portion_small _)]

/-- Disjoint balls at spacing h. The floor is rounded up, so this also
works when the certified segment is shorter than one spacing. -/
theorem tube_area (hh : h ∈ Ioc (0:ℝ) (1/4)) (hp : clearance z X p (1+h))
    (hx : strict z X x) (hl : euclid p x^2 ≤ K^2*h)
    (hz : euclid p z ≤ 4) (hm : euclid p x ≤ 1) :
    π/16 * portion K * h * euclid p x ≤ mass z X := by
  rcases (euclid_nn p x).eq_or_lt with he|hd
  · rw [← he,mul_zero]; exact measureReal_nonneg
  have hh₀ := hh.1
  let L := euclid p x
  have hL : 0 < L := hd
  let n := ⌊portion K * L / h⌋₊ + 1
  let t (i : Fin n) := (i.val:ℝ)*h/L
  let B (i : Fin n) := ball (blend p x (t i)) (h/4)
  have ht (i : Fin n) : t i ∈ Icc 0 (portion K) := by
    have hi : (i.val:ℝ) ≤ portion K * L / h :=
      (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)).trans (Nat.floor_le (by
        have := portion_pos K; positivity))
    exact ⟨by unfold t; positivity,
      (div_le_iff₀ hL).mpr ((le_div_iff₀ hh₀).mp hi)⟩
  have hsep (i j : Fin n) (he : i < j) : Disjoint (B i) (B j) := by
    have hij : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast (show i.val+1 ≤ j.val from he)
    have he' : h ≤ (t j-t i)*L := by
      unfold t
      rw [sub_mul,div_mul_cancel₀ _ hL.ne',div_mul_cancel₀ _ hL.ne']
      linarith [mul_le_mul_of_nonneg_right hij hh₀.le]
    have hu : t i ≤ t j :=
      sub_nonneg.mp (nonneg_of_mul_nonneg_left (hh₀.le.trans he') hL)
    refine disjoint_left.mpr fun q hi hj => ?_
    have he'' := euclid_tri (blend p x (t j)) q.2 (blend p x (t i))
    rw [blend_span _ _ hu,euclid_sym x p,euclid_sym (blend p x (t j)) q.2] at he''
    change h ≤ (t j-t i)*euclid p x at he'
    linarith [hi.2,hj.2]
  have hd' : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    exact (lt_or_gt_of_ne hij).elim (hsep i j) fun h => (hsep j i h).symm
  have hs := iUnion_subset fun i => tube_ball hh hp hx hl (ht i) hz hm
  refine le_trans ?_ (measureReal_mono hs (field_finite _ _))
  rw [measureReal_iUnion_fintype hd' (fun _ => ball_meas _ _)
    (fun _ => (ball_mass _ (by positivity)).trans_ne ENNReal.ofReal_ne_top)]
  simp only [B,ball_real _ (by positivity : 0 ≤ h/4),Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have hn : portion K * L / h < (n:ℝ) := by
    unfold n
    push_cast
    exact Nat.lt_floor_add_one _
  have hf := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hh₀).mp hn).le
    (mul_nonneg pi_pos.le hh₀.le)
  unfold L at hf
  linarith only [hf]

end RsaFormal.ForceFront.DiskDecision
