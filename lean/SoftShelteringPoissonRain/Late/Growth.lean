import SoftShelteringPoissonRain.Late.Choice

/-! # A logarithmic horizon, with explicit finite-time comparisons -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Late
open Window Midpoint

open Local SoftSheltering

open Real (exp log)
variable {v T E ε εs εt : ℝ} {J D : ℕ}

def horizon (E T : ℝ) := 1 + log (1 + E*T)

theorem horizon_ge (hE : 0 ≤ E) (hT : 0 ≤ T) : 1 ≤ horizon E T :=
  le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg hE hT)))

theorem H_le (hv : 0 ≤ v) (he : v ≤ E) (hT : 0 ≤ T) :
    H v T ≤ horizon E T := by
  have hh := horizon_ge (hv.trans he) hT
  rcases le_or_gt (v*T) 1 with h|h
  · rw [H_early hv hT h]
    exact (sub_le_self _ (Real.exp_pos _).le).trans hh
  have hv' := pos_of_mul_pos_left (zero_lt_one.trans h) hT
  have hm := Real.log_le_log (zero_lt_one.trans h)
    ((mul_le_mul_of_nonneg_right he hT).trans (le_add_of_nonneg_left zero_le_one))
  have hn : 0 ≤ log (1+E*T) := (Real.log_nonneg h.le).trans hm
  rw [H_late hv' h.le,horizon]
  refine add_le_add le_rfl ?_
  rw [div_le_iff₀ (Real.exp_pos _)]
  exact ((sub_le_self _ zero_le_one).trans hm).trans
    (le_mul_of_one_le_right hn (Real.one_le_exp_iff.mpr zero_le_one))

/-- Natural ceilings handle depths below zero. -/
private theorem round_le {x y c : ℝ} (hy : 1 ≤ y) (hc : 0 ≤ c) (hx : x ≤ c*y) :
    (⌈x⌉₊:ℝ) ≤ (c+1)*y := by
  rcases le_total 0 x with hx'|hx'
  · exact (Nat.ceil_lt_add_one hx').le.trans (by rw [add_mul,one_mul]; exact add_le_add hx hy)
  · rw [Nat.ceil_eq_zero.mpr hx',Nat.cast_zero]
    have := zero_le_one.trans hy
    positivity

def ringFactor (J D : ℕ) (ε : ℝ) :=
  3 + 4 * exp 1 * D + (toleranceDepth J ε : ℝ)

theorem ring_growth (J D : ℕ) (ε : ℝ) (hv : 0 ≤ v) (he : v ≤ E) (hT : 0 ≤ T) :
    (rings J D v T ε : ℝ) + 1 ≤ ringFactor J D ε * horizon E T := by
  have hh := horizon_ge (hv.trans he) hT
  let k := 4 * exp 1 * D
  let N := ⌈k * H v T⌉₊
  let M := toleranceDepth J ε
  have hk : 0 ≤ k := by unfold k; positivity
  have hn : (N:ℝ) ≤ (k+1) * horizon E T :=
    round_le hh hk (mul_le_mul_of_nonneg_left (H_le hv he hT) hk)
  have hm : (M:ℝ) ≤ M * horizon E T := le_mul_of_one_le_right (by positivity) hh
  have hb : rings J D v T ε + 1 ≤ 2 + N + M := by
    change max 2 (max N M) - 2 + 1 ≤ _
    omega
  have hb' : (rings J D v T ε:ℝ) + 1 ≤ 2 + N + (M:ℝ) := by exact_mod_cast hb
  change _ ≤ (3+k+M) * horizon E T
  linarith only [hh,hn,hm,hb']

def depthFactor := 2 + 1 / log 2

theorem depth_growth (hE : 0 < E) (hT : 0 < T) :
    1 + (depth E⁻¹ T:ℝ) ≤ depthFactor * horizon E T := by
  have hh := horizon_ge hE.le hT.le
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  have hg : log (T/E⁻¹) / log 2 ≤ (1 / log 2) * horizon E T := by
    rw [one_div,← div_eq_inv_mul,div_le_div_iff_of_pos_right hl,div_inv_eq_mul,mul_comm T]
    exact (Real.log_le_log (by positivity) (le_add_of_nonneg_left zero_le_one)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hx := round_le hh (by positivity) hg
  unfold depth depthFactor
  linarith only [hx,hh]

namespace Frame
variable {F : Frame} {K : Set Point}

def radius (F : Frame) (E T εs : ℝ) := rings (F.C F.d) (F.C F.d-1) (F.v E) T εs

def M (F : Frame) (E T εs : ℝ) := F.C (((F.radius E T εs:ℝ)+1) * F.d)

def bins (F : Frame) (E T εs εt : ℝ) := divisions (F.M E T εs) εt

theorem bins_pos (F : Frame) (E T εs εt : ℝ) : 0 < F.bins E T εs εt :=
  divisions_pos _ _

theorem error_ok (F : Frame) (hE : 0 ≤ E) (hT : 0 ≤ T) (hs : 0 < εs) (ht : 0 < εt) :
    F.error E T (F.radius E T εs) (F.bins E T εs εt) ≤ εt + εs :=
  add_le_add (time_ok (F.M E T εs) ht)
    (rings_ok _ _ (le_min (sq_nonneg _) hE) hT hs)

def radiusFactor (F : Frame) (εs : ℝ) := ringFactor (F.C F.d) (F.C F.d-1) εs

def sideFactor (F : Frame) (εs : ℝ) := 2 * (F.d/F.ℓ * F.radiusFactor εs + 1) + 1

def binFactor (F : Frame) (εs εt : ℝ) := F.sideFactor εs * Real.sqrt (3/(8*εt)) + 1

theorem radius_growth (F : Frame) (εs : ℝ) (hE : 0 ≤ E) (hT : 0 ≤ T) :
    (F.radius E T εs:ℝ) + 1 ≤ F.radiusFactor εs * horizon E T :=
  ring_growth _ _ _ (le_min (sq_nonneg _) hE) (min_le_right _ _) hT

theorem side_growth (hf : F.Fits K) (εs : ℝ) (hE : 0 ≤ E) (hT : 0 ≤ T) :
    (F.span (((F.radius E T εs:ℝ)+1) * F.d) : ℝ) ≤ F.sideFactor εs * horizon E T := by
  have hh := horizon_ge hE hT
  have hp := hf.step
  have hd := d_pos hf
  have hc : 0 ≤ F.radiusFactor εs := by unfold radiusFactor ringFactor; positivity
  have he : ((F.radius E T εs:ℝ)+1) * F.d / F.ℓ ≤
      (F.d/F.ℓ * F.radiusFactor εs) * horizon E T := by
    convert mul_le_mul_of_nonneg_left (F.radius_growth εs hE hT)
      (show 0 ≤ F.d/F.ℓ by positivity) using 1 <;> ring
  have hx := round_le hh (by positivity) he
  unfold span sideFactor
  push_cast
  linarith only [hh,hx]

theorem cell_growth (hf : F.Fits K) (εs : ℝ) (hE : 0 ≤ E) (hT : 0 ≤ T) :
    (F.M E T εs:ℝ) ≤ F.sideFactor εs ^ 2 * horizon E T ^ 2 := by
  rw [M,C,Nat.cast_pow,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (side_growth hf εs hE hT) 2

theorem bin_growth (hf : F.Fits K) (εs : ℝ) (hE : 0 ≤ E) (hT : 0 ≤ T)
    (ht : 0 < εt) :
    (F.bins E T εs εt:ℝ) ≤ F.binFactor εs εt * horizon E T := by
  have hh := horizon_ge hE hT
  have h₁ := d_pos hf
  have h₂ := hf.step
  have hc : 0 ≤ F.sideFactor εs := by
    unfold sideFactor radiusFactor ringFactor
    positivity
  have hs : Real.sqrt (3 * F.M E T εs / (8*εt)) ≤
      (F.sideFactor εs * Real.sqrt (3/(8*εt))) * horizon E T := by
    let s := (F.span (((F.radius E T εs:ℝ)+1) * F.d):ℝ)
    have he : 3 * (F.M E T εs:ℝ) / (8*εt) = s^2 * (3/(8*εt)) := by
      rw [M,C,Nat.cast_pow]
      unfold s
      ring
    rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (show 0 ≤ s by unfold s; positivity),
      mul_right_comm (F.sideFactor εs)]
    exact mul_le_mul_of_nonneg_right (side_growth hf εs hE hT) (Real.sqrt_nonneg _)
  rw [bins,divisions,Nat.cast_max,Nat.cast_one]
  refine max_le ?_ (round_le hh (by positivity) hs)
  exact hh.trans (le_mul_of_one_le_left (zero_le_one.trans hh) (le_add_of_nonneg_left
    (mul_nonneg hc (Real.sqrt_nonneg _))))

/-- The actual list length counts time bins only. -/
theorem grid_growth (hf : F.Fits K) (εs : ℝ) (hE : 0 < E) (hT : 0 < T)
    (ht : 0 < εt) :
    ((dyadic (F.bins E T εs εt) E⁻¹ T).length:ℝ) ≤
      (F.binFactor εs εt * depthFactor) * horizon E T ^ 2 := by
  rw [(dyadic_mesh (inv_pos.mpr hE) hT (F.bins_pos E T εs εt)).1,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one,sq,mul_mul_mul_comm]
  have hb := bin_growth hf εs hE.le hT.le ht
  exact mul_le_mul hb (depth_growth hE hT) (by positivity) ((Nat.cast_nonneg _).trans hb)

end Frame
end RsaFormal.ForceFront.Late
