import SoftShelteringPoissonRain.DiskDecision.RiskBound

/-! # Linear packing in separated fixed-width annuli -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

def radius (i : ℕ) := (32:ℝ)*(i+1)
def capacityAt (i : ℕ) := 4*(32*(i+1)+5)^2
def shellCap (i : ℕ) := 2048*(i+1)

def fringe (z : Point) (i : ℕ) := halo z (radius i) \ ball z (radius i)

theorem radius_ge (i) : 32 ≤ radius i := by
  unfold radius
  linarith [Nat.cast_nonneg (α := ℝ) i]

theorem radius_gap {i j} (h : i < j) : radius i + 32 ≤ radius j := by
  have hh : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast h
  unfold radius; linarith

theorem fringe_in {z : Point} {i} {q : Pose} (h : q ∈ fringe z i) :
    radius i ≤ euclid q.2 z ∧ euclid q.2 z < radius i + 4 :=
  ⟨le_of_not_gt fun hl => h.2 ⟨h.1.1,hl⟩,h.1.2⟩

variable {ι : Type} {s : Finset ι} {q : ι → Atom} {z : Point} {i : ℕ} {X : Sky}

theorem sum_disks (h : RegularRain (arena z) plane X) (hi : Function.Injective q)
    (hw : ∀ i, q i ∈ winnersAt (arena z) X) (s : Finset ι) :
    poseMeasure.real (⋃ j ∈ s, ball (q j).1.2 (1/2)) = s.card * (π*(1/2)^2) := by
  let B := fun j => ball (q j).1.2 (1/2)
  have hd : (↑s : Set ι).PairwiseDisjoint B := by
    intro j _ k _ hjk
    refine disjoint_left.mpr fun p hp hp' => ?_
    apply winners_compatible h.1 h.2.1 (hw j) (hw k) (hi.ne hjk)
    apply (Disk.collision rfl _ _).mpr
    have he := euclid_tri (q j).1.2 p.2 (q k).1.2
    rw [euclid_sym (q j).1.2 p.2] at he
    linarith [hp.2,hp'.2]
  rw [measureReal_biUnion_finset (f := B) hd (fun _ _ => ball_meas _ _) (fun _ _ =>
    (ball_mass _ (by norm_num)).trans_ne ENNReal.ofReal_ne_top)]
  simp only [B,ball_real _ (by norm_num : (0:ℝ) ≤ 1/2),Finset.sum_const,nsmul_eq_mul]

theorem halo_include (hs : ∀ j ∈ s, (q j).1 ∈ halo z (radius i)) :
    (⋃ j ∈ s, ball (q j).1.2 (1/2)) ⊆ ball z (radius i+5) := by
  refine iUnion₂_subset fun j hj p hp => ⟨hp.1,(euclid_tri _ (q j).1.2 _).trans_lt ?_⟩
  linarith [(hs j hj).2,hp.2]

theorem halo_cap (h : RegularRain (arena z) plane X) (hi : Function.Injective q)
    (hw : ∀ j, q j ∈ winnersAt (arena z) X)
    (hs : ∀ j ∈ s, (q j).1 ∈ halo z (radius i)) : s.card ≤ capacityAt i := by
  have hp : 0 ≤ radius i+5 := by linarith [radius_ge i]
  have hm := measureReal_mono (halo_include hs) ((ball_mass z hp).trans_ne ENNReal.ofReal_ne_top)
  rw [sum_disks h hi hw,ball_real z hp] at hm
  apply (Nat.cast_le (α := ℝ)).mp
  apply (mul_le_mul_iff_left₀ pi_pos).mp
  unfold capacityAt
  push_cast
  unfold radius at hm
  linarith only [hm]

theorem fringe_cap (h : RegularRain (arena z) plane X) (hi : Function.Injective q)
    (hw : ∀ j, q j ∈ winnersAt (arena z) X)
    (hs : ∀ j ∈ s, (q j).1 ∈ fringe z i) : s.card ≤ shellCap i := by
  let A := ball z (radius i+5)
  let B := ball z (radius i-1)
  have hp : 0 ≤ radius i+5 := by linarith [radius_ge i]
  have hf : poseMeasure A ≠ ⊤ := (ball_mass z hp).trans_ne ENNReal.ofReal_ne_top
  have hl : B ⊆ A := fun _ h => ⟨h.1,by linarith [h.2]⟩
  have hu : (⋃ j ∈ s, ball (q j).1.2 (1/2)) ⊆ A \ B := by
    intro p h
    refine ⟨halo_include (s := s) (q := q) (i := i) (fun j hj => (hs j hj).1) h,?_⟩
    intro hb
    obtain ⟨j,hj,hq⟩ := mem_iUnion₂.mp h
    have he := euclid_tri (q j).1.2 p.2 z
    rw [euclid_sym _ p.2] at he
    linarith [hq.2,hb.2,(fringe_in (hs j hj)).1]
  have hm := measureReal_mono hu (measure_ne_top_of_subset sdiff_subset hf)
  rw [sum_disks h hi hw,measureReal_sdiff hl (ball_meas _ _) hf,
    show A = ball z (radius i+5) from rfl,show B = ball z (radius i-1) from rfl,
    ball_real _ hp,ball_real _ (by linarith [radius_ge i])] at hm
  apply (Nat.cast_le (α := ℝ)).mp
  apply (mul_le_mul_iff_left₀ pi_pos).mp
  unfold shellCap
  push_cast
  unfold radius at hm
  linarith only [hm,mul_nonneg pi_pos.le (Nat.cast_nonneg (α := ℝ) i),pi_pos]

end RsaFormal.ForceFront.DiskDecision
