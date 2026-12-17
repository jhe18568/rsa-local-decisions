import SoftShelteringPoissonRain.Fluctuation.Tails.Finite

/-! # Measurable disjoint square annuli exhaust the whole exterior -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Grid

def near (b : ℝ) := Icc (-b) b ×ˢ Icc (-b) b

def exterior (d : ℝ) (j : ℕ) := (near (radius d j))ᶜ

def annulus (d : ℝ) (j : ℕ) := near (radius d (j+1)) \ near (radius d j)

variable {d b : ℝ} {j m : ℕ} {x : Point}

theorem near_iff : x ∈ near b ↔ dist (0:Point) x ≤ b := by
  simp only [near,mem_prod,mem_Icc,Prod.dist_eq,Real.dist_eq,Prod.fst_zero,Prod.snd_zero,
    max_le_iff,zero_sub,abs_neg,abs_le]

theorem far_iff : x ∈ exterior d j ↔ radius d j < dist (0:Point) x :=
  not_congr near_iff |>.trans not_le

theorem near_meas (b) : MeasurableSet (near b) := measurableSet_Icc.prod measurableSet_Icc

theorem near_finite (b) : volume (near b) ≠ ∞ :=
  (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne

theorem near_volume (hb : 0 ≤ b) : volume.real (near b) = 4*b^2 := by
  rw [near,Measure.volume_eq_prod,measureReal_prod_prod,Real.volume_real_Icc,
    max_eq_left (by linarith)]
  ring

theorem radius_mono (hd : 0 < d) : Monotone (radius d) := by
  intro i j h
  unfold radius; gcongr

theorem radius_limit (hd : 0 < d) : Tendsto (radius d) atTop atTop := by
  have h : Tendsto (fun i : ℕ => 4*(i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  exact (tendsto_atTop_mono (g := fun i : ℕ => 4*(i:ℝ)+1)
    (fun _ => le_add_of_nonneg_right zero_le_one) h).atTop_mul_const hd

theorem near_mono (hd : 0 < d) (h : j ≤ m) : near (radius d j) ⊆ near (radius d m) :=
  fun _ hx => near_iff.mpr ((near_iff.mp hx).trans (radius_mono hd h))

theorem annulus_volume (hd : 0 < d) (j : ℕ) :
    volume (annulus d j) = ENNReal.ofReal (d^2 * shellFactor j) := by
  have h : volume.real (annulus d j) = d^2 * shellFactor j := by
    rw [annulus,measureReal_sdiff (near_mono hd (Nat.le_succ j)) (near_meas _) (near_finite _),
      near_volume (by unfold radius; positivity),near_volume (by unfold radius; positivity),
      area_increment]
  rw [← h,measureReal_def,annulus,ENNReal.ofReal_toReal
    (measure_ne_top_of_subset sdiff_subset (near_finite _))]

theorem annulus_disjoint (hd : 0 < d) (m : ℕ) :
    Pairwise (Function.onFun Disjoint (fun i : ℕ => annulus d (i+m))) := by
  have h {i j : ℕ} (he : i < j) : Disjoint (annulus d (i+m)) (annulus d (j+m)) :=
    disjoint_left.mpr fun _ hi hj => hj.2 (near_mono hd (by omega) hi.1)
  exact fun _ _ ne => (lt_or_gt_of_ne ne).elim h fun e => (h e).symm

theorem annulus_union (hd : 0 < d) (m : ℕ) : exterior d m = ⋃ i : ℕ, annulus d (i+m) := by
  ext x
  rw [mem_iUnion]
  constructor
  · intro hx
    have he : ∃ i : ℕ, x ∈ near (radius d (i+m+1)) := by
      obtain ⟨i,hi⟩ := ((radius_limit hd).eventually
        (eventually_ge_atTop (dist (0:Point) x))).exists
      exact ⟨i,near_iff.mpr (hi.trans (radius_mono hd (by omega)))⟩
    refine ⟨Nat.find he,Nat.find_spec he,?_⟩
    cases hi : Nat.find he with
    | zero => simpa [exterior] using hx
    | succ i =>
      rw [Nat.succ_add]
      exact Nat.find_min he (show i < Nat.find he by omega)
  · rintro ⟨i,hi⟩ hm
    exact hi.2 (near_mono hd (by omega) hm)

end RsaFormal.ForceFront.Fluctuation
