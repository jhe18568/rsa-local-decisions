import SoftShelteringPoissonRain.DiskDecision.StarNet

/-! # From a linear dependency of contact rows to a symmetric stress -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {ι : Type} [Fintype ι]

abbrev Table (ι : Type) := ι → Point
abbrev Stress (ι : Type) := ι → ι → ℝ

def loads (x : Table ι) (f : Stress ι) : Table ι :=
  fun i => ∑ j, f i j • (x i-x j)

theorem loads_add (x : Table ι) (f g : Stress ι) : loads x (f+g) = loads x f + loads x g := by
  ext i : 1
  simp [loads,add_smul,Finset.sum_add_distrib]

theorem loads_sub (x : Table ι) (f g : Stress ι) : loads x (f-g) = loads x f - loads x g := by
  ext i : 1
  simp [loads,sub_smul,Finset.sum_sub_distrib]

theorem loads_mul (x : Table ι) (t : ℝ) (f : Stress ι) : loads x (t • f) = t • loads x f := by
  ext i : 1
  simp [loads,Finset.smul_sum,mul_smul]

theorem two_terms {f : ι → Point} {i j : ι} (hij : i ≠ j)
    (h : ∀ k, k ≠ i → k ≠ j → f k = 0) : ∑ k, f k = f i + f j := by
  refine (Finset.sum_subset (f := f) (Finset.subset_univ ({i,j} : Finset ι)) ?_).symm.trans
    (Finset.sum_pair hij)
  intro k _ hk
  exact h k (fun e => hk (by simp [e])) (fun e => hk (by simp [e]))

theorem two_forces {u v : Point} {a b : ℝ} (ha : a ≠ 0) (h : a • u + b • v = 0) :
    det u v = 0 := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp at hx hy
  have he : a * det u v = 0 := by
    unfold det
    linarith only [congrArg (· * v.2) hx,congrArg (· * v.1) hy]
  exact (mul_eq_zero.mp he).resolve_left ha

variable {x : Table ι} {H : Finset ι} {f : Stress ι} {i j : ι}

def Supported (x : Table ι) (H : Finset ι) (f : Stress ι) :=
  (∀ i j, f i j = f j i) ∧
  ∀ i j, f i j ≠ 0 → euclid (x i) (x j) = 1 ∧ (i ∈ H ∨ j ∈ H)

theorem equilibrium_net (hi : Function.Injective x) (hc : H.card ≤ 3)
    (hf : Supported x H f) (he : loads x f = 0) :
    StarNet x H (fun i j => f i j ≠ 0) := by
  refine ⟨hi,hc,fun {i j} h => (hf.1 i j) ▸ h,
    fun {i j} h => (hf.2 i j h).1,fun {i j} h => (hf.2 i j h).2,?_⟩
  intro i j hj
  have hu := (hf.2 i j hj).1
  have hsum : ∑ k, f i k • (x i-x k) = 0 := congrFun he i
  have hk : ∃ k, f i k ≠ 0 ∧ j ≠ k := by
    by_contra! h
    rw [Finset.sum_eq_single j (fun b _ hb => by
      rw [show f i b = 0 from by_contra fun hn => hb (h b hn).symm,zero_smul])
      (by simp)] at hsum
    have hg := sub_eq_zero.mp ((smul_eq_zero.mp hsum).resolve_left hj)
    rw [hg,zero_dist] at hu
    norm_num at hu
  obtain ⟨k,hk,hjk⟩ := hk
  by_cases h : ∃ l, f i l ≠ 0 ∧ j ≠ l ∧ k ≠ l
  · obtain ⟨l,hl,hjl,hkl⟩ := h
    exact .inr ⟨k,l,hk,hl,hjk,hjl,hkl⟩
  refine .inl ⟨k,hk,unit_collinear hu (hf.2 i k hk).1 (hi.ne hjk) ?_⟩
  rw [two_terms hjk (fun l h₁ h₂ => by
    rw [show f i l = 0 from by_contra fun hn => h ⟨l,hn,h₁.symm,h₂.symm⟩,zero_smul])] at hsum
  have hd := two_forces hj hsum
  simp [det] at hd ⊢
  linarith only [hd]

theorem zero_stress (hi : Function.Injective x) (hc : H.card ≤ 3)
    (hf : Supported x H f) (he : loads x f = 0) : f = 0 := by
  funext i j
  exact by_contra fun hn => (equilibrium_net hi hc hf he).impossible (i := i) (a := j) hn

def linkStress (i j : ι) : Stress ι :=
  fun a b => if (a=i ∧ b=j) ∨ (a=j ∧ b=i) then 1 else 0

def edge (x : Table ι) (e : ι × ι) := loads x (linkStress e.1 e.2)

theorem edge_eval (x : Table ι) {i j : ι} (h : i ≠ j) (k : ι) :
    edge x (i,j) k = if k=i then x i-x j else if k=j then x j-x i else 0 := by
  by_cases hi : k = i
  · subst k
    simp [edge,loads,linkStress,h,ite_smul]
  by_cases hj : k = j
  · subst k
    simp [edge,loads,linkStress,hi,ite_smul]
  simp [edge,loads,linkStress,hi,hj]

end RsaFormal.ForceFront.DiskDecision
