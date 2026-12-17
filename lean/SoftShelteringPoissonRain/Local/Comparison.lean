import SoftShelteringPoissonRain.Local.Normalize

/-! # A comparison principle for arbitrary families across finitely many clock knots -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Local
open Window

variable {S : Scene}

variable {I : Type*} {T : ℝ}

/-- A finite set of breakpoints costs nothing under continuity. -/
private theorem end_le {f : ℝ → ℝ} (K : Finset ℝ) {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ∉ K → ∃ d, HasDerivAt f d x ∧ d ≤ 0) :
    f b ≤ f a := by
  induction K using Finset.induction_on generalizing a b with
  | empty =>
    have hh (x) (hx : x ∈ interior (Icc a b)) := hd x (by rwa [interior_Icc] at hx) (by simp)
    have hm : AntitoneOn f (Icc a b) :=
      antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc
        (fun x hx => (hh x hx).choose_spec.1.differentiableAt.differentiableWithinAt)
        (fun x hx => (hh x hx).choose_spec.1.deriv.trans_le (hh x hx).choose_spec.2)
    exact hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  | @insert c K _ ih =>
    by_cases h : c ∈ Ioo a b
    · have h₁ := ih h.1.le (hc.mono (Icc_subset_Icc le_rfl h.2.le))
        (fun x hx hn => hd x ⟨hx.1,hx.2.trans h.2⟩ (by simp [hn,hx.2.ne]))
      have h₂ := ih h.2.le (hc.mono (Icc_subset_Icc h.1.le le_rfl))
        (fun x hx hn => hd x ⟨h.1.trans hx.1,hx.2⟩ (by simp [hn,hx.1.ne']))
      exact h₂.trans h₁
    exact ih hab hc (fun x hx hn => hd x hx (by
      have hne : x ≠ c := by rintro rfl; exact h hx
      simp [hne,hn]))

/-- The auxiliary rate L may depend on the entire finite window. No such
constant occurs in the conclusion. No supremum need be attained or
differentiable with respect to time. -/
private theorem upper_comparison (_hT : 0 ≤ T) (K : Finset ℝ) (m : ℝ → I → ℝ)
    (hc : ∀ i, ContinuousOn (fun s => m s i) (Icc 0 T))
    (h0 : ∀ i, m 0 i ≤ 0)
    (hB : ∃ B, ∀ s ∈ Icc 0 T, ∀ i, m s i ≤ B)
    {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hd : ∀ s ∈ Ioo 0 T, s ∉ K → ∀ M, 0 ≤ M → (∀ i, m s i ≤ M) →
      ∀ i, ∃ d, HasDerivAt (fun r => m r i) d s ∧ d + L * m s i ≤ C * M) :
    ∀ s ∈ Icc 0 T, ∀ i, m s i ≤ 0 := by
  let D := 2*C + 1
  have hp : 0 < D := by unfold D; positivity
  let Z := {x : ℝ | ∃ t ∈ Icc 0 T, ∃ i, x = m t i / Real.exp (D*t)}
  let R := sSup (insert 0 Z)
  obtain ⟨B,hb⟩ := hB
  have hsup : BddAbove (insert 0 Z) := by
    refine ⟨max 0 B,?_⟩
    rintro x (rfl|⟨t,ht,i,rfl⟩)
    · exact le_max_left _ _
    rw [div_le_iff₀ (Real.exp_pos _)]
    exact (hb t ht i).trans ((le_max_right _ _).trans
      (le_mul_of_one_le_right (le_max_left _ _) (Real.one_le_exp_iff.mpr (mul_nonneg hp.le ht.1))))
  have hr : 0 ≤ R := le_csSup hsup (mem_insert _ _)
  have hbound (s) (hs : s ∈ Icc 0 T) (i) : m s i ≤ R * Real.exp (D*s) :=
    (div_le_iff₀ (Real.exp_pos _)).mp (le_csSup hsup (Or.inr ⟨s,hs,i,rfl⟩))
  have hh (s) (hs : s ∈ Icc 0 T) (i) : m s i ≤ R/2 * Real.exp (D*s) := by
    let H (t : ℝ) := Real.exp (L*t) * (m t i - R/2 * Real.exp (D*t))
    have hcont : ContinuousOn H (Icc 0 s) := by
      have hm := (hc i).mono (Icc_subset_Icc le_rfl hs.2)
      unfold H
      fun_prop
    have hdiff (t) (ht : t ∈ Ioo 0 s) (hn : t ∉ K) :
        ∃ d, HasDerivAt H d t ∧ d ≤ 0 := by
      have ht' : t ∈ Ioo 0 T := ⟨ht.1,ht.2.trans_le hs.2⟩
      obtain ⟨d,hd',hu⟩ := hd t ht' hn _ (mul_nonneg hr (Real.exp_pos _).le)
        (hbound t (Ioo_subset_Icc_self ht')) i
      have hm (l : ℝ) := ((hasDerivAt_id' t).const_mul l).exp
      refine ⟨_, (hm L).fun_mul (hd'.sub ((hm D).const_mul (R/2))),?_⟩
      simp only [mul_one]
      have hnn := mul_nonneg hr (Real.exp_pos (D*t)).le
      have hll := mul_nonneg hL hnn
      have he : D = 2*C+1 := rfl
      calc
        _ = Real.exp (L*t) * ((d+L*m t i) - (L+D)*(R*Real.exp (D*t))/2) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by
          linarith only [hu,hnn,hll,congrArg (fun a => a*(R*Real.exp (D*t))) he])
    have he := end_le K hs.1 hcont hdiff
    have hi : H 0 ≤ 0 := by
      simp only [H,mul_zero,Real.exp_zero,mul_one,one_mul]
      linarith [h0 i]
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (he.trans hi) (Real.exp_pos _))
  have hu : R ≤ R/2 := by
    apply csSup_le (insert_nonempty _ _)
    rintro x (rfl|⟨t,ht,i,rfl⟩)
    · exact div_nonneg hr (by norm_num)
    exact (div_le_iff₀ (Real.exp_pos _)).mpr (hh _ ht i)
  exact fun t ht i => (hbound t ht i).trans
    (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hu]) (Real.exp_pos _).le)

/-- Signed version. A scalar barrier covers both signs of each state
difference. Constants that multiply only the excess above the barrier
can be arbitrarily large but must be uniform for the fixed window. -/
theorem compare_abs (hT : 0 ≤ T) (K : Finset ℝ) {g d : ℝ → I → ℝ}
    {b b' : ℝ → ℝ} (hc : ∀ i, ContinuousOn (fun t => g t i) (Icc 0 T))
    (hbc : ContinuousOn b (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, t ∉ K → ∀ i, HasDerivAt (fun s => g s i) (d t i) t)
    (hbd : ∀ t ∈ Ioo 0 T, t ∉ K → HasDerivAt b (b' t) t)
    (hi : ∀ i, |g 0 i| ≤ b 0)
    (hb : ∃ B, ∀ t ∈ Icc 0 T, ∀ i, |g t i| ≤ B + b t)
    {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hstep : ∀ t ∈ Ioo 0 T, t ∉ K → ∀ M, 0 ≤ M → (∀ i, |g t i| ≤ b t + M) →
      ∀ i r, |r| = 1 → r * d t i ≤ b' t + L * (b t + M - r * g t i) + C * M) :
    ∀ t ∈ Icc 0 T, ∀ i, |g t i| ≤ b t := by
  let J := I × {r : ℝ // |r| = 1}
  let m (t : ℝ) (j : J) := j.2.val * g t j.1 - b t
  have low (t M : ℝ) (hh : ∀ j, m t j ≤ M) (i : I) : |g t i| ≤ b t + M := by
    have h₁ := hh (i,⟨1,abs_one⟩)
    have h₂ := hh (i,⟨-1,by norm_num⟩)
    simp only [m] at h₁ h₂
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have he (t) (j : J) : m t j ≤ |g t j.1| - b t := by
    have h := le_abs_self (j.2.val * g t j.1)
    rw [abs_mul,j.2.property,one_mul] at h
    exact sub_le_sub h le_rfl
  obtain ⟨B,hB⟩ := hb
  have hc' (j : J) : ContinuousOn (fun t => m t j) (Icc 0 T) :=
    (continuousOn_const.mul (hc j.1)).sub hbc
  have hu := upper_comparison hT K m hc'
    (fun j => (he _ j).trans (sub_nonpos.mpr (hi _)))
    ⟨B,fun t ht j => (he t j).trans (sub_le_iff_le_add.mpr (hB t ht _))⟩
    hL (add_nonneg hL hC) (by
      intro t ht hn M hM hm j
      have hw := hstep t ht hn M hM (low t M hm) j.1 j.2 j.2.property
      refine ⟨_,((hd t ht hn j.1).const_mul j.2.val).sub (hbd t ht hn),?_⟩
      unfold m
      linarith only [hw])
  simpa only [add_zero] using fun t ht => low t _ (hu t ht)

end RsaFormal.ForceFront.Local
