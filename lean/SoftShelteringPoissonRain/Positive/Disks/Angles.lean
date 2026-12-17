import SoftShelteringPoissonRain.Positive.Disks.Rays

/-! # How much of the relative angle gives complete double exclusion -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Round
open Real Disk

def arcCover (b c a : ℝ) := ∀ x, cos b ≤ cos x ∨ cos c ≤ cos (x-a)

theorem two_arcs {b c a : ℝ} (hb : b ∈ Ico 0 π) (hc : c ∈ Ico 0 π)
    (ha : a ∈ Icc 0 π) : arcCover b c a ↔ 2*π ≤ a+b+c := by
  obtain ⟨ha₀,ha₁⟩ := ha
  constructor
  · intro h
    by_contra! h'
    have hg : max b (a+c) < min (2*π-b) (a+2*π-c) := by
      rw [max_lt_iff,lt_min_iff,lt_min_iff]
      constructor <;> constructor <;> linarith [hb.2,hc.2]
    obtain ⟨x,h₁,h₂⟩ := exists_between hg
    rw [max_lt_iff] at h₁
    rw [lt_min_iff] at h₂
    have he : x ∈ Icc 0 (2*π) := ⟨hb.1.trans h₁.1.le,by linarith [hb.1,h₂.1]⟩
    have he' : x-a ∈ Icc 0 (2*π) := ⟨by linarith [hc.1,h₁.2],by linarith [h₂.2,hc.1]⟩
    exact (h x).elim ((cap_gap hb he).mpr ⟨h₁.1,h₂.1⟩).not_ge
      ((cap_gap hc he').mpr ⟨by linarith [h₁.2],by linarith [h₂.2]⟩).not_ge
  · intro h x
    by_cases hh : cos b ≤ cos x
    · exact .inl hh
    let y := toIcoMod two_pi_pos 0 x
    have hy : y ∈ Icc 0 (2*π) := by
      have hi := toIcoMod_mem_Ico two_pi_pos 0 x
      exact ⟨hi.1,by simpa [y] using hi.2.le⟩
    have he : cos y = cos x := cos_periodic.sub_zsmul_eq _
    have he' : cos (y-a) = cos (x-a) := (cos_periodic.sub_const a).sub_zsmul_eq _
    have h₃ := (cap_gap hb hy).mp (he.trans_lt (not_le.mp hh))
    have h₄ : |y-a| ≤ c := abs_le.mpr ⟨by linarith [h₃.1],by linarith [h₃.2]⟩
    right
    rw [← he',← cos_abs (y-a)]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hc.2.le h₄

theorem arc_iff {b c a : ℝ} (hb : b ∈ Ico 0 π) (hc : c ∈ Ico 0 π) (ha : |a| ≤ π) :
    arcCover b c a ↔ 2*π ≤ |a|+b+c := by
  rw [← two_arcs hb hc (show |a| ∈ Icc 0 π from ⟨abs_nonneg _,ha⟩)]
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]
    have he (x y : ℝ) : cos (-x-y) = cos (x- -y) := by
      rw [show -x-y = -(x- -y) by ring,cos_neg]
    constructor
    · intro h x; simpa only [cos_neg,he] using h (-x)
    · intro h x; simpa only [cos_neg,he,neg_neg] using h (-x)

theorem double_iff {S : Scene} (h : S.K = K) {z : Point} {x : vector 2}
    {r s t a : ℝ} (hr : r ∈ window) (hs : s ∈ window) (ha : |a| ≤ π)
    (hx : (x 0).2 = orbit z r t) (hy : (x 1).2 = orbit z s (t+a))
    (hc : Zone.compatiblePoses S x) :
    poseMeasure (residue S (ball z (1/2)) x) = 0 ↔ 2*π ≤ |a|+beta r+beta s := by
  rw [circle_test h hc,← arc_iff (beta_range hr) (beta_range hs) ha]
  constructor
  · intro hf b
    have hh := hf _ (orbit_dist z (show (0:ℝ) ≤ 1/2 by norm_num) (b+t))
    rwa [hx,hy,arc z hr,arc z hs,add_sub_cancel_right,show b+t-(t+a) = b-a by ring] at hh
  · intro hf w hw
    obtain ⟨b,hb⟩ := orbit_exists z w
    rw [hw] at hb
    rw [hx,hy,hb,arc z hr,arc z hs,show b-(t+a) = b-t-a by ring]
    exact hf (b-t)

def compatibleWidth (r s : ℝ) := arccos ((1-r^2-s^2)/(2*r*s))

theorem compatible_iff {S : Scene} (h : S.K = K) {z : Point} {x : vector 2}
    {r s t a : ℝ} (hr : r ∈ window) (hs : s ∈ window) (ha : |a| ≤ π)
    (hx : (x 0).2 = orbit z r t) (hy : (x 1).2 = orbit z s (t+a)) :
    Zone.compatiblePoses S x ↔ π - |a| ≤ compatibleWidth r s := by
  have he : Zone.compatiblePoses S x ↔ 1 ≤ euclid (x 0).2 (x 1).2 := by
    refine ⟨fun hc => le_of_not_gt fun h' => hc 0 1 (by decide) ((collision h _ _).mpr h'),?_⟩
    intro h' i j hn hc
    have hh := (collision h _ _).mp hc
    fin_cases i <;> fin_cases j
    · exact hn rfl
    · exact h'.not_gt hh
    · exact h'.not_gt ((euclid_sym _ _).trans_lt hh)
    · exact hn rfl
  have h₀ : 0 < 2*r*s := by
    have hr' : 0 < r := by linarith [hr.1]
    have hs' : 0 < s := by linarith [hs.1]
    positivity
  have h₁ : -1 ≤ (1-r^2-s^2)/(2*r*s) := by
    rw [le_div_iff₀ h₀]; nlinarith [hr.1,hr.2,hs.1,hs.2]
  have h₂ : (1-r^2-s^2)/(2*r*s) ≤ 1 := by
    rw [div_le_iff₀ h₀]; nlinarith [hr.1,hs.1]
  rw [he,hx,hy,← sq_le_sq₀ zero_le_one (euclid_nn _ _),law_cos,
    show t-(t+a) = -a by ring,cos_neg,compatibleWidth,
    ← strictAntiOn_cos.le_iff_ge (show arccos ((1-r^2-s^2)/(2*r*s)) ∈ Icc 0 π from
      ⟨arccos_nonneg _,arccos_le_pi _⟩)
      (show π-|a| ∈ Icc 0 π from ⟨sub_nonneg.mpr ha,sub_le_self _ (abs_nonneg _)⟩),
    cos_arccos h₁ h₂,cos_pi_sub,cos_abs,div_le_iff₀ h₀]
  constructor <;> intro <;> linarith

end Round

end RsaFormal.ForceFront.Positive
