import SoftShelteringPoissonRain.DiskDecision.LateRank

/-! # The diameter-limit radius and altitude rows -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {ι : Type} {x : Table ι} {p : Point} {i j k l : ι}

structure Flat (x : Table ι) (p : Point) (i j k : ι) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  first : euclid p (x i) = 1
  third : euclid p (x k) = 1
  opp : Opp p (x i) (x j)

theorem Opp.flip {a b : Point} (h : Opp p a b) : Opp p b a :=
  (neg_eq_iff_eq_neg.mp (Eq.symm h))

theorem Flat.second (h : Flat x p i j k) : euclid p (x j) = 1 := by
  rw [euclid_sym,← len_sub,show x j-p = _ from h.opp,← neg_one_smul ℝ,
    len_smul,len_sub,euclid_sym (x i) p,h.first]
  norm_num

theorem Flat.flip (h : Flat x p i j k) : Flat x p j i k :=
  ⟨h.ij.symm,h.jk,h.ik,h.second,h.third,h.opp.flip⟩

/-- A third point on the circle is transverse to the diameter. -/
theorem Flat.off_line (h : Flat x p i j k) (hs : Function.Injective x) :
    det (x i-p) (x k-p) ≠ 0 := by
  intro he
  have hf := unit_collinear h.first h.third (hs.ne h.ik) he
  exact h.jk (hs (sub_left_inj.mp (Eq.trans h.opp (Eq.symm hf))))

variable [Fintype ι]

def ends (i j : ι) (a : ι) : ℝ := if a = i ∨ a = j then 1/2 else 0

def arm (x : Table ι) (i j k : ι) := edge x (i,k) + edge x (j,k) - edge x (i,j)

theorem Flat.radial (h : Flat x p i j k) : Radial x p (ends i j) := by
  refine ⟨fun a => ?_,?_,fun a ha => ?_,?_⟩
  · unfold ends; split <;> norm_num
  · rw [← Finset.sum_subset (Finset.subset_univ ({i,j} : Finset ι)) (f := ends i j)
      (fun k _ hk => by simp only [Finset.mem_insert,Finset.mem_singleton] at hk; simp [ends,hk]),
      Finset.sum_pair h.ij]
    norm_num [ends]
  · by_cases hi : a = i
    · exact hi ▸ h.first
    · by_cases hj : a = j
      · exact hj ▸ h.second
      · simp [ends,hi,hj] at ha
  · rw [two_terms h.ij (fun k h₁ h₂ => by simp [ends,h₁,h₂])]
    simp only [ends,or_true,true_or,ite_true,← smul_add,← h.opp.twice,smul_smul]
    norm_num

theorem Flat.at_third (h : Flat x p i j k) :
    arm x i j k k = (2:ℝ) • (x k - p) := by
  simp only [arm,Pi.sub_apply,Pi.add_apply,edge_eval _ h.ik,edge_eval _ h.jk,
    edge_eval _ h.ij,ite_eq_right h.ik.symm,ite_eq_right h.jk.symm,ite_true,smul_sub,h.opp.twice]
  rw [two_smul]
  abel

theorem Flat.off_third (h : Flat x p i j k) (hl : l ≠ i) (hl' : l ≠ j) (hl'' : l ≠ k) :
    arm x i j k l = 0 := by
  simp [arm,edge_eval _ h.ik,edge_eval _ h.jk,edge_eval _ h.ij,hl,hl',hl'']

theorem Flat.at_first (h : Flat x p i j k) :
    arm x i j k i = x j - x k := by
  simp [arm,edge_eval _ h.ik,edge_eval _ h.jk,edge_eval _ h.ij,h.ij,h.ik]

theorem Flat.at_second (h : Flat x p i j k) :
    arm x i j k j = x i - x k := by
  simp [arm,edge_eval _ h.ik,edge_eval _ h.jk,edge_eval _ h.ij,h.ij.symm,h.jk]

omit [Fintype ι] in
theorem Flat.transverse (h : Flat x p i j k) (hs : Function.Injective x) (t : ℝ) :
    x j - x k ≠ t • (x i-p) := by
  intro he
  have hu : x k-p = (-1-t) • (x i-p) := by
    rw [show x k-p = (x j-p)-(x j-x k) by abel,show x j-p = _ from h.opp,he,
      sub_smul,neg_one_smul]
  apply h.off_line hs
  rw [hu]
  simp [det]; ring

end RsaFormal.ForceFront.DiskDecision
