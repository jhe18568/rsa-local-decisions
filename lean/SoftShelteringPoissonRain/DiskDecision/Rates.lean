import SoftShelteringPoissonRain.DiskDecision.Channel

/-! # Free-area lower bounds in the comparison integral, including its last stage -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {ι : Type} [LinearOrder ι]

def stage (z : Point) (R : ℝ) (x : Table ι) (j : ι) :=
  {q ∈ ball z (R+2) | ∀ i < j, 1 ≤ euclid (q.2-z) (x i)}

theorem stage_anti (z R) (x : Table ι) {i j} (h : i ≤ j) : stage z R x j ⊆ stage z R x i :=
  fun _ hp => ⟨hp.1,fun _ hu => hp.2 _ (hu.trans_le h)⟩

theorem stage_finite (z R) (x : Table ι) (j : ι) : poseMeasure (stage z R x j) ≠ ⊤ :=
  ((Disk.win_compact z _).isBounded.subset
    (show stage z R x j ⊆ _ from inter_subset_left.trans (ball_sub _ _))).measure_lt_top.ne

variable {z y n e : Point} {R a b : ℝ} {x : Table ι} {j : ι}

theorem stage_ball (b₀ : 0 < b) (hb : b ≤ 1) (hy : euclid y (x j) ≤ 1)
    (hx : len (x j) ≤ R) (he : ∀ i < j, 1+b ≤ euclid y (x i)) :
    ball (y+z) (b/2) ⊆ stage z R x j := by
  intro p hp
  have hh := hp.2
  rw [pose_shift] at hh
  constructor
  · refine ⟨hp.1,?_⟩
    rw [← len_sub,len]
    exact (euclid_tri _ y _).trans_lt (by
      have hf := euclid_tri y (x j) 0
      unfold len at hx
      linarith)
  · intro i hi
    have hf := euclid_tri y (p.2-z) (x i)
    rw [euclid_sym y (p.2-z)] at hf
    linarith [he _ hi]

theorem strip_price {D : Set Pose} (hD : poseMeasure D ≠ ⊤)
    (hb : 0 < b) (ha : 0 ≤ a) (he : 1 ≤ len e)
    (hs : ∀ s ∈ Icc 0 a, ball (y+s • e) (b/2) ⊆ D) :
    (π/4)*a*b ≤ poseMeasure.real D := by
  let m := ⌊a/b⌋₊ + 1
  let B (i : Fin m) := ball (y+((i.val:ℝ)*b) • e) (b/2)
  have hs' (i : Fin m) : B i ⊆ D := by
    have hi : (i.val:ℝ) ≤ a/b :=
      (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)).trans (Nat.floor_le (by positivity))
    exact hs _ ⟨by positivity,(le_div_iff₀ hb).mp hi⟩
  have hsep (i j : Fin m) (hij : i < j) : Disjoint (B i) (B j) := by
    have hle : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
    have hdist : b ≤ euclid (y+((j.val:ℝ)*b) • e) (y+((i.val:ℝ)*b) • e) := by
      have h : b ≤ (j.val:ℝ)*b-(i.val:ℝ)*b := by
        linarith [mul_le_mul_of_nonneg_right hle hb.le]
      rw [← len_sub,add_sub_add_left_eq_sub,← sub_smul,len_smul,abs_of_pos (hb.trans_le h)]
      exact h.trans (le_mul_of_one_le_right (hb.le.trans h) he)
    refine disjoint_left.mpr fun p hp hq => ?_
    have hh := euclid_tri (y+((j.val:ℝ)*b) • e) p.2 (y+((i.val:ℝ)*b) • e)
    rw [euclid_sym _ p.2] at hh
    linarith [hp.2,hq.2]
  have hd : Pairwise (Function.onFun Disjoint B) :=
    fun i j h => (lt_or_gt_of_ne h).elim (hsep i j) fun h => (hsep j i h).symm
  have hh := measureReal_mono (iUnion_subset hs') hD
  rw [measureReal_iUnion_fintype hd (fun _ => ball_meas _ _)
    (fun _ => (ball_mass _ (by positivity)).trans_ne ENNReal.ofReal_ne_top)] at hh
  simp only [B,ball_real _ (by positivity : 0 ≤ b/2),Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hh
  have hn : a/b < (m:ℝ) := by unfold m; push_cast; exact Nat.lt_floor_add_one _
  linarith only [hh,mul_le_mul_of_nonneg_right ((div_lt_iff₀ hb).mp hn).le
    (mul_nonneg pi_pos.le hb.le)]

def baseArea : ℝ := π/(4*128^2)

theorem baseArea_pos : 0 < baseArea := by unfold baseArea; positivity

variable [Fintype ι] {J : Finset ι} {d : Depth ι} {L : ℕ}

theorem stage_rate (hb : balancedDepth J d) (hm : Matches J d x) (hL : maxLevel d = L)
    (hj : j ∈ J) (hx : len (x j) ≤ R) (z : Point) :
    baseArea * scale (clockCost d L j) ≤ poseMeasure.real (stage z R x j) := by
  obtain ⟨n,e,hn,he,hs⟩ := free_strip hb hm hL hj
  let b := widthAt d L j 2
  let a := widthAt d L j 3
  have ha : 0 < a := width_pos _ _ _ _
  have h₀ : 0 < b := width_pos _ _ _ _
  have h₁ : b ≤ a := width_order _ _ _
  have h₂ : a ≤ 1/128 := width_small _ _ _ _
  have hu (s) (ht : s ∈ Icc 0 a) :
      ball (x j+b • n+z+s • e) (b/2) ⊆ stage z R x j := by
    rw [show x j+b • n+z+s • e = x j+s • e+b • n+z by abel]
    apply stage_ball h₀ (by linarith) _ hx (hs s ht)
    linarith [shift_bounded (x j) n e ht ⟨h₀.le,h₁⟩ hn.2 (he.trans_le hn.2)]
  refine le_trans ?_ (strip_price (stage_finite z R x j) h₀ ha.le (hn.1.trans_eq he.symm) hu)
  unfold a b baseArea widthAt clockCost scale
  rw [pow_add]
  exact le_of_eq (by ring)

theorem last_rate (hb : balancedDepth J d) (hm : Matches J d x) (hL : maxLevel d = L)
    (hj : j ∈ J) (hx : len (x j) ≤ R) (z : Point) {i} (hi : i ≤ j) :
    baseArea * scale (2*levelAt d L j) ≤ poseMeasure.real (stage z R x i) := by
  have he : clockCost d L j ≤ 2*levelAt d L j := by
    rw [clockCost,two_mul,levelAt]
    exact Nat.add_le_add (depth_anti _ _ _ (by decide)) (depth_anti _ _ _ (by decide))
  exact (mul_le_mul_of_nonneg_left (scale_anti he) baseArea_pos.le).trans
    ((stage_rate hb hm hL hj hx z).trans
      (measureReal_mono (stage_anti _ _ _ hi) (stage_finite _ _ _ _)))

end RsaFormal.ForceFront.DiskDecision
