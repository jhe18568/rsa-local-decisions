import SoftShelteringPoissonRain.DiskDecision.ContactRank

/-! # Force vectors for a limiting radius row on arbitrary labels -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {ι : Type} [Fintype ι]

def radiusRow (x : Table ι) (p : Point) (w : ι → ℝ) : Table ι :=
  fun i => w i • (x i-p)

structure Radial (x : Table ι) (p : Point) (w : ι → ℝ) : Prop where
  nn : ∀ i, 0 ≤ w i
  mass : ∑ i, w i = 1
  unit : ∀ i, w i ≠ 0 → euclid p (x i) = 1
  center : ∑ i, w i • x i = p

def distribute (l : Fin 3 → ι) (w : Weights) (i : ι) :=
  ∑ k ∈ Finset.univ.filter (fun k => l k = i), w k

theorem distribute_sum {V : Type} [AddCommMonoid V] [Module ℝ V]
    (l : Fin 3 → ι) (w : Weights) (f : ι → V) :
    ∑ i, distribute l w i • f i = ∑ k, w k • f (l k) := by
  rw [← Finset.sum_fiberwise Finset.univ l (fun k => w k • f (l k))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [distribute,Finset.sum_smul]
  exact Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]

theorem Support.radial_force {x : Table ι} {p} {l : Fin 3 → ι} {w : Weights}
    (h : Support p 1 (x ∘ l) w) : Radial x p (distribute l w) := by
  refine ⟨fun i => Finset.sum_nonneg (fun k _ => h.nn k),
    (Finset.sum_fiberwise _ l w).trans h.mass,fun i hi => ?_,
    (distribute_sum l w x).trans h.center⟩
  by_contra hn
  apply hi
  unfold distribute
  apply Finset.sum_eq_zero
  intro k hk
  have he := (Finset.mem_filter.mp hk).2
  exact (hn (by rw [← he]; exact h.radial k)).elim

variable {x : Table ι} {p q : Point} {w : ι → ℝ} {i j : ι}

theorem Radial.some_weight (h : Radial x p w) : ∃ i, w i ≠ 0 := by
  by_contra! hn
  have he := h.mass
  simp [hn] at he

theorem Radial.not_single (h : Radial x p w) (i : ι) : ∃ j, w j ≠ 0 ∧ j ≠ i := by
  by_contra! hn
  have he : ∀ j ≠ i, w j = 0 := fun j hj => by_contra fun hh => hj (hn j hh)
  have hw := h.mass
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ h => he j h)] at hw
  have hp := h.center
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ h => by
    rw [he j h,zero_smul]),hw,one_smul] at hp
  have hf := h.unit i (by simp [hw])
  rw [hp,zero_dist] at hf
  norm_num at hf

theorem Radial.zero_sum (h : Radial x p w) : ∑ i, radiusRow x p w i = 0 := by
  simp only [radiusRow,smul_sub,Finset.sum_sub_distrib,h.center,← Finset.sum_smul,h.mass,
    one_smul,sub_self]

theorem Radial.nonzero (h : Radial x p w) {i} (hi : w i ≠ 0) : radiusRow x p w i ≠ 0 := by
  rw [radiusRow,Ne,smul_eq_zero,sub_eq_zero]
  exact fun h' => h'.elim hi fun he => by
    have ht := h.unit i hi
    rw [he,zero_dist] at ht
    norm_num at ht

theorem Radial.balance (h : Radial x p w) (v : Point) : ∑ i, w i * dot (x i-p) v = 0 := by
  let f : Point →ₗ[ℝ] ℝ := {
    toFun := fun x => dot x v
    map_add' := by intros; simp [dot]; ring
    map_smul' := by intros; simp [dot]; ring }
  have hh := congrArg f h.zero_sum
  simp only [radiusRow,map_sum,map_smul,map_zero,smul_eq_mul] at hh
  exact hh

theorem Radial.spare (h : Radial x p w) (hd : p ≠ q) :
    ∃ i, w i ≠ 0 ∧ euclid q (x i) ≠ 1 := by
  by_contra! hn
  have he (i) : w i * dot (x i-p) (q-p) = w i * (euclid p q^2 / 2) := by
    by_cases hw : w i = 0
    · simp [hw]
    have hh := cosine_rule (x i) p q
    rw [h.unit i hw,hn i hw] at hh
    exact congrArg (w i * ·) (by linarith only [hh])
  have hf := h.balance (q-p)
  simp_rw [he] at hf
  rw [← Finset.sum_mul,h.mass,one_mul] at hf
  exact hd (zero_iff.mp (sq_eq_zero_iff.mp (by linarith only [hf])))

end RsaFormal.ForceFront.DiskDecision
