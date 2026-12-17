import SoftShelteringPoissonRain.DiskDecision.BeltCriteria

/-! # Pathwise elimination of the annular weights at each individual last time -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {I : Finset ℕ} {i : ℕ} {z : Point} {X : Sky}

theorem fringe_unique {p : Pose} {i j} (hi : p ∈ fringe z i) (hj : p ∈ fringe z j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · linarith [(fringe_in hi).2,(fringe_in hj).1,radius_gap h]
  · exact h
  · linarith [(fringe_in hj).2,(fringe_in hi).1,radius_gap h]

theorem log_sum (hr : RegularRain (arena z) plane (X ∩ space plane)) (I t) :
    (logScore z I X t).toReal = ∑ i ∈ I, (logScore z {i} X t).toReal := by
  let F := fun A => (member_finite hr A t).toFinset
  have he (A) : (logScore z A X t).toReal = ∑ p ∈ F A, lateLog p := by
    rw [logScore_eq hr,ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ hp =>
      lateLog_nonneg hr ((member_finite hr A t).mem_toFinset.mp hp).1)]
  simp_rw [he]
  induction I using Finset.induction_on with
  | empty =>
    have h : F ∅ = ∅ := by ext; simp [F,ringMembers]
    simp [h]
  | @insert j I hj ih =>
    have h : F (insert j I) = F {j} ∪ F I := by
      ext
      simp only [F,Finite.mem_toFinset,Finset.mem_union,ringMembers,mem_ofPred_eq,
        Finset.mem_insert,Finset.mem_singleton]
      grind
    have hd : Disjoint (F {j}) (F I) := by
      refine Finset.disjoint_left.mpr fun p hp hq => ?_
      obtain ⟨k,hk,h₁⟩ := ((member_finite hr {j} t).mem_toFinset.mp hp).2.1
      obtain ⟨l,hl,h₂⟩ := ((member_finite hr I t).mem_toFinset.mp hq).2.1
      exact hj (((Finset.mem_singleton.mp hk).symm.trans (fringe_unique h₁ h₂)) ▸ hl)
    rw [h,Finset.sum_union hd,ih,Finset.sum_insert hj]

def enough (I : Finset ℕ) :=
  (∀ i ∈ I, 0 < i) ∧ 4 ≤ I.card * smallTilt * exteriorPower

theorem enough_exists : ∃ I, enough I := by
  have hp := mul_pos smallTilt_pos exteriorPower_pos
  obtain ⟨n,hn⟩ := exists_nat_ge (4 / (smallTilt * exteriorPower))
  refine ⟨Finset.Icc 1 n,fun _ h => (Finset.mem_Icc.mp h).1,?_⟩
  rw [Nat.card_Icc,show n+1-1 = n by omega,mul_assoc]
  exact (div_le_iff₀ hp).mp hn

theorem choose_tilt (hI : enough I) (f : ℕ → ℝ) (h₀ : 0 ≤ f 0) :
    0 ≤ -2*f 0 + exteriorPower * (∑ i ∈ I, f i) ∨
    ∃ i ∈ I, 0 ≤ -2*f i + smallTilt * f 0 := by
  apply or_iff_not_imp_right.mpr
  intro hn
  push Not at hn
  have ht := Finset.sum_le_sum (s := I) (f := fun _ => smallTilt * f 0) (g := fun i => 2*f i)
    (fun i hi => by linarith [hn i hi])
  rw [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at ht
  linarith only [mul_le_mul_of_nonneg_right hI.2 h₀,
    mul_le_mul_of_nonneg_left ht exteriorPower_pos.le]

def beltWeight (z : Point) (I : Finset ℕ) (X : Sky) (t : ℝ) (i : ℕ) :=
  exponentialWeight (logScore z {i} X t).toReal (logScore z {0} X t).toReal (tilt i) *
    (if i = 0 then ringWeight z I X t else 1)

/-- Some annular term pays at least the original unweighted summand.
The choice may differ for different tuples and is used only inside
a finite sum bound, never as an independence assertion. -/
theorem unweight (hr : RegularRain (arena z) plane (X ∩ space plane))
    (hI : enough I) (t) : ∃ i ∈ insert 0 I, 1 ≤ beltWeight z I X t i := by
  let f := fun i => (logScore z {i} X t).toReal
  rcases choose_tilt hI f ENNReal.toReal_nonneg with h|⟨i,hi,h⟩
  · refine ⟨0,Finset.mem_insert_self _ _,?_⟩
    rw [beltWeight,ite_eq_left rfl,exponentialWeight,tilt,ite_eq_left rfl,zero_mul,add_zero,
      ringWeight,log_sum hr I,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,
      ENNReal.one_le_ofReal,one_le_exp_iff]
    exact h
  · refine ⟨i,Finset.mem_insert_of_mem hi,?_⟩
    have hn := (hI.1 i hi).ne'
    rw [beltWeight,ite_eq_right hn,mul_one,exponentialWeight,tilt,ite_eq_right hn,
      ENNReal.one_le_ofReal,one_le_exp_iff]
    exact h

end RsaFormal.ForceFront.DiskDecision
