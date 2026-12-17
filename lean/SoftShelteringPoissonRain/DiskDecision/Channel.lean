import SoftShelteringPoissonRain.DiskDecision.Axes

/-! # A strip of eligible centres at each waiting stage -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {x y n e : Point} {s b a : ℝ}

theorem away_grows (h : 0 ≤ dot (x-y) e) (hs : 0 ≤ s) :
    euclid x y ≤ euclid (x+s • e) y := by
  rw [← sq_le_sq₀ (euclid_nn _ _) (euclid_nn _ _),move_sq]
  exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))

theorem first_clear (hn : x-y = n) (hl : 1 ≤ len n)
    (he : 0 ≤ dot (x-y) e) (hs : 0 ≤ s) (hb : 0 ≤ b) :
    1+b ≤ euclid (x+s • e+b • n) y := by
  have hd : x+b • n-y = (1+b) • n := by
    rw [add_sub_right_comm,hn,add_smul,one_smul]
  rw [add_right_comm x]
  refine le_trans ?_ (away_grows ?_ hs)
  · rw [← len_sub,hd,len_smul,abs_of_nonneg (by positivity)]
    exact le_mul_of_one_le_right (by positivity) hl
  · rw [hd,dot_smul,← hn]
    exact mul_nonneg (by positivity) he

theorem shift_bounded (x n e : Point) (hs : s ∈ Icc 0 a) (hb : b ∈ Icc 0 a)
    (hn : len n ≤ 2) (he : len e ≤ 2) :
    euclid (x+s • e+b • n) x ≤ 4*a := by
  refine (euclid_tri _ (x+s • e) _).trans ?_
  rw [move_dist _ _ hb.1,move_dist _ _ hs.1]
  linarith [mul_le_mul_of_nonneg_left hn hb.1,mul_le_mul_of_nonneg_left he hs.1,hb.2,hs.2]

theorem offset_clear (h : 1+8*b ≤ euclid x y) (hn : len n ≤ 2) (hb : 0 ≤ b) :
    1+b ≤ euclid (x+b • n) y := by
  have he := euclid_tri x (x+b • n) y
  rw [euclid_sym x (x+b • n),move_dist _ _ hb] at he
  linarith [mul_le_mul_of_nonneg_left hn hb]

variable {ι : Type} [LinearOrder ι] [Fintype ι] {J : Finset ι}
  {d : Depth ι} {u : Table ι} {L : ℕ} {j : ι}

def widthAt (d : Depth ι) (L : ℕ) (j : ι) (b : ℕ) :=
  scale (axisDepth d L j b) / 128

theorem width_pos (d : Depth ι) (L j b) : 0 < widthAt d L j b :=
  div_pos (scale_pos _) (by norm_num)

theorem width_small (d : Depth ι) (L j b) : widthAt d L j b ≤ 1/128 :=
  div_le_div_of_nonneg_right (scale_le _) (by norm_num)

theorem width_order (d : Depth ι) (L j) : widthAt d L j 2 ≤ widthAt d L j 3 :=
  div_le_div_of_nonneg_right (scale_anti (depth_anti d L j (by decide : 2 ≤ 3))) (by norm_num)

theorem room_width (hm : Matches J d u) (hj : j ∈ J) {i} (hi : i < j)
    {b} (h : d (i,j) ≤ axisDepth d L j b) :
    1+8*widthAt d L j b ≤ euclid (u j) (u i) := by
  have hl := (hm j hj i hi).1
  rw [scale_step] at hl
  rw [widthAt,euclid_sym]
  linarith [scale_anti h]

/-- The displacement perpendicular to the first direction does no harm
to either of the two closest rows. The normal shift is paid by the
second gap. The remaining rows have the full third gap in reserve. -/
theorem free_strip (hd : balancedDepth J d) (hm : Matches J d u) (hL : maxLevel d = L)
    (hj : j ∈ J) :
    ∃ n e, len n ∈ Icc 1 2 ∧ len e = len n ∧
      ∀ s ∈ Icc 0 (widthAt d L j 3), ∀ i < j,
        1+widthAt d L j 2 ≤ euclid (u j+s • e+widthAt d L j 2 • n) (u i) := by
  obtain ⟨n,e,hn,he,ha,hb⟩ := rate_axes hd hm hL hj
  have hw := width_order d L j
  have hp := (width_pos d L j 2).le
  refine ⟨n,e,hn,he,fun s hs i hi => ?_⟩
  by_cases h₁ : axisDepth d L j 3 < d (i,j)
  · have he' := hb _ h₁
    by_cases h₂ : axisDepth d L j 2 < d (i,j)
    · exact first_clear (ha _ h₂) hn.1 he' hs.1 hp
    · exact offset_clear ((room_width hm hj hi (le_of_not_gt h₂)).trans
        (away_grows he' hs.1)) hn.2 hp
  · have ht := euclid_tri (u j) (u j+s • e+widthAt d L j 2 • n) (u i)
    rw [euclid_sym (u j) (u j+s • e+widthAt d L j 2 • n)] at ht
    linarith only [ht,hw,hp,room_width hm hj hi (le_of_not_gt h₁),
      shift_bounded (u j) n e hs ⟨hp,hw⟩ hn.2 (he.trans_le hn.2)]

end RsaFormal.ForceFront.DiskDecision
