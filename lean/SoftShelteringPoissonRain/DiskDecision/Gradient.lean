import SoftShelteringPoissonRain.DiskDecision.MergeRank

/-! # Identifying Fréchet derivatives with the force vectors used for rank -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {ι : Type} [Fintype ι]

def work (F u : Table ι) := ∑ i, dot (F i) (u i)

def spike (i : ι) (v : Point) : Table ι := fun j => if j = i then v else 0

def toRow : (Table ι →L[ℝ] ℝ) →ₗ[ℝ] Table ι where
  toFun f i := (f (spike i (1,0)),f (spike i (0,1)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def grad (f : Table ι → ℝ) (x : Table ι) := toRow (fderiv ℝ f x)

theorem dot_smul (r : ℝ) (x y : Point) : dot (r • x) y = r * dot x y := by
  simp [dot]; ring

theorem work_smul (r : ℝ) (F v : Table ι) : work (r • F) v = r * work F v := by
  simp only [work,Pi.smul_apply,dot_smul,Finset.mul_sum]

theorem work_add (F G v : Table ι) : work (F+G) v = work F v + work G v := by
  have he (a b : Point) : ∀ x, dot (a+b) x = dot a x + dot b x := by
    intro x; simp [dot]; ring
  simp only [work,Pi.add_apply,he,Finset.sum_add_distrib]

theorem work_sub (F G v : Table ι) : work (F-G) v = work F v - work G v := by
  simp only [work,Pi.sub_apply,dot_sub,Finset.sum_sub_distrib]

theorem work_spike (F : Table ι) (i : ι) (v : Point) : work F (spike i v) = dot (F i) v := by
  unfold work
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ h => by simp [spike,h,dot])]
  simp [spike]

theorem work_toRow (f : Table ι →L[ℝ] ℝ) (v) : work (toRow f) v = f v := by
  have he (i) : dot (toRow f i) (v i) = f (spike i (v i)) := by
    have hg : spike i (v i) = (v i).1 • spike i (1,0) + (v i).2 • spike i (0,1) := by
      funext j
      by_cases h : j = i
      · subst j
        ext <;> simp [spike]
      · simp [spike,h]
    rw [hg,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    change f _ * _ + f _ * _ = _
    ring
  have hh : ∑ i, spike i (v i) = v := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
      (fun k _ h => by simp [spike,h.symm])]
    simp [spike]
  simp only [work,he,← map_sum,hh]

theorem grad_eq {f : Table ι → ℝ} {x A : Table ι}
    (h : ∀ v, fderiv ℝ f x v = work A v) : grad f x = A := by
  funext i
  unfold grad
  change (fderiv ℝ f x _,fderiv ℝ f x _) = A i
  rw [h,h,work_spike,work_spike]
  simp [dot]

theorem grad_add {f g : Table ι → ℝ} {x : Table ι} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    grad (fun y => f y + g y) x = grad f x + grad g x := by
  change grad (f+g) x = _
  rw [grad,(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv,map_add]
  rfl

theorem grad_sub {f g : Table ι → ℝ} {x : Table ι} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    grad (fun y => f y - g y) x = grad f x - grad g x := by
  change grad (f-g) x = _
  rw [grad,(hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv,map_sub]
  rfl

theorem work_edge (x v : Table ι) {i j : ι} (hn : i ≠ j) :
    work (edge x (i,j)) v = dot (x i-x j) (v i-v j) := by
  unfold work
  have h₀ (k) (hi : k ≠ i) (hj : k ≠ j) : dot (edge x (i,j) k) (v k) = 0 := by
    simp [edge_eval _ hn,hi,hj,dot]
  have hi : edge x (i,j) i = x i-x j := by rw [edge_eval _ hn,ite_eq_left rfl]
  have hj : edge x (i,j) j = x j-x i := by rw [edge_eval _ hn,ite_eq_right hn.symm,ite_eq_left rfl]
  rw [(Finset.sum_subset (f := fun k => dot (edge x (i,j) k) (v k))
    (Finset.subset_univ ({i,j} : Finset ι))
    (fun k _ h => h₀ k (fun e => h (by simp [e])) (fun e => h (by simp [e])))).symm,
    Finset.sum_pair hn,hi,hj,dot_sub_right,dot_sub,dot_sub]
  simp only [dot_sub]; ring

end RsaFormal.ForceFront.DiskDecision
