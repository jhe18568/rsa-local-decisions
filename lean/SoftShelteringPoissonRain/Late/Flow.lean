import SoftShelteringPoissonRain.Late.Jump

/-! # Evolution of the survival factor along a fixed finite input -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Late
open Window Midpoint

open Local
namespace Targets
variable {S : Scene} {α : Type} [Fintype α] (L : Targets S α) {u t v : ℝ} {n : ℕ}

variable {a : Rain} {j : Fin a.1} {K : Finset α} {A : Set (α → ℝ)}

def drift (K : Finset α) (A : Set (α → ℝ)) (a : Rain) (t : ℝ) :=
  L.rate K t a * L.V K A t a

theorem drift_int (K : Finset α) (hA : MeasurableSet A) (a : Rain)
    (ht : t ≤ u) (hu : u ≤ S.T) :
    IntervalIntegrable (L.drift K A a) volume t u := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have hm : Measurable (fun s => L.rate K s a * L.V K A s a) :=
    ((L.rate_meas K).comp (measurable_prodMk_right (y := a))).mul
      ((L.V_meas K hA).comp (measurable_prodMk_right (y := a)))
  unfold IntegrableOn drift
  refine (integrable_const (L.ceiling * L.cap)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
  rw [Real.norm_of_nonneg (mul_nonneg (L.rate_nn _ _ _) (L.V_nn _ _ _ _))]
  exact mul_le_mul (L.rate_le _ _ _) (L.V_le _ _ (hs.2.trans hu) _) (L.V_nn _ _ _ _)
    ((L.rate_nn K s a).trans (L.rate_le K s a))

theorem flow (K : Finset α) (A : Set (α → ℝ)) (ht : t ≤ u)
    (hg : ∀ k, (a.2 k).2 < u → (a.2 k).2 ≤ t) :
    (∫ s in t..u, L.drift K A a s) = L.V K A u a - L.potential K A t u a := by
  have hc (s : ℝ) (hs : s ∈ Ioc t u) :
      L.drift K A a s = L.rate K u a * L.potential K A s u a := by
    have hx (k) : (a.2 k).2 < s ↔ (a.2 k).2 < u :=
      ⟨fun h => h.trans_le hs.2,fun h => (hg k h).trans_lt hs.1⟩
    have hm (i) : L.m i s a = L.m i u a := by
      have he : L.legal i s a = L.legal i u a := by
        ext p
        simp only [legal_iff,hx]
      rw [m,m,he]
    have hr : L.rate K s a = L.rate K u a := by simp only [rate,hm]
    have he : L.event K A s a ↔ L.event K A u a := by
      have hstamp : L.stamp s a = L.stamp u a := by funext; simp only [stamp,hx]
      simp only [event,exactly,found,hstamp,hx]
    rw [drift,V,potential,potential,hr]
    exact congrArg (L.rate K u a * ·) (if_congr he rfl rfl)
  rw [intervalIntegral.integral_congr_ae
    (g := fun s => L.rate K u a * L.potential K A s u a)
    (Filter.Eventually.of_forall fun s hs => hc s (by rwa [uIoc_of_le ht] at hs)),V]
  by_cases he : L.event K A u a
  · simp only [potential,ite_eq_left he]
    have hd (x : ℝ) : HasDerivAt (fun y => Real.exp (y * L.rate K u a))
        (L.rate K u a * Real.exp (x * L.rate K u a)) x := by
      convert ((hasDerivAt_id' x).mul_const (L.rate K u a)).exp using 1
      ring
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  · simp [potential,he]

omit [Fintype α] in
theorem ticks_last (h : Last a u j) (ht : 0 < (a.2 j).2) (i : α)
    (f : ℝ → Rain → ℝ) :
    L.ticks i f u a = L.ticks i f (a.2 j).2 a +
      if L.mark i a j then f (a.2 j).2 a else 0 := by
  rw [ticks,ticks,← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add (f := fun k =>
      if L.mark i a k ∧ (a.2 k).2 ∈ Ioo 0 (a.2 j).2 then f (a.2 k).2 a else 0)
      _ (Finset.mem_univ j)]
  simp only [mem_Ioo,ht,h.1,and_self,and_true,lt_self_iff_false,and_false,ite_false,add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have he : (a.2 k).2 < u ↔ (a.2 k).2 < (a.2 j).2 :=
    ⟨fun hx => (h.2 k hx).resolve_left (Finset.mem_erase.mp hk).1,fun hx => hx.trans h.1⟩
  simp only [he]

def start (K : Finset α) (A : Set (α → ℝ)) :=
  if K = ∅ ∧ (fun _ : α => (0 : ℝ)) ∈ A then (1 : ℝ) else 0

theorem empty_past (K : Finset α) (A : Set (α → ℝ))
    (he : ∀ k, ¬ (a.2 k).2 < u) : L.potential K A 0 u a = start K A := by
  have hx : L.exactly K u a ↔ K = ∅ := by
    simp only [exactly,found,he,and_false,exists_false,false_iff]
    exact Finset.eq_empty_iff_forall_notMem.symm
  have hs : L.stamp u a = fun _ => 0 := by ext; simp [stamp,he]
  rw [potential,start,zero_mul,Real.exp_zero]
  exact if_congr (and_congr hx (by rw [hs])) rfl rfl

theorem pathwise (K : Finset α) (hA : MeasurableSet A)
    (ha : Function.Injective (Prod.snd ∘ a.2)) (hs : inside (S.F ×ˢ Ioo 0 S.T) a)
    (hu₀ : 0 ≤ u) (hu : u ≤ S.T) :
    L.V K A u a + (∑ i ∈ Kᶜ, L.ticks i (L.V K A) u a) ≤
      start K A + (∫ t in (0:ℝ)..u, L.drift K A a t) +
        ∑ i ∈ K, L.ticks i (L.gain K A i) u a := by
  let R (s : ℝ) := Finset.univ.filter (fun k => (a.2 k).2 < s)
  have mem (s k) : k ∈ R s ↔ (a.2 k).2 < s := by simp [R]
  induction u using (measure (fun s => (R s).card)).wf.induction with
  | h u ih =>
    by_cases hn : (R u).Nonempty
    · obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image _ (fun k => (a.2 k).2) hn
      have ht := (mem _ _).mp hj
      have h₀ := (hs j).2.1
      have hg (k) (hk : (a.2 k).2 < u) : (a.2 k).2 ≤ (a.2 j).2 :=
        hmax k ((mem _ _).mpr hk)
      have hj' : Last a u j := ⟨ht,fun k hk =>
        (hg k hk).eq_or_lt.imp_left (fun e => ha e)⟩
      have hr : R (a.2 j).2 ⊂ R u := by
        refine (Finset.ssubset_iff_of_subset (fun k hk =>
          (mem _ _).mpr (((mem _ _).mp hk).trans ht))).mpr ⟨j,hj,?_⟩
        rw [mem]
        exact lt_irrefl _
      have hprev := ih _ (Finset.card_lt_card hr) h₀.le (ht.le.trans hu)
      have hdrop := L.jump K A hj' h₀.le
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (L.drift_int K hA a h₀.le (ht.le.trans hu)) (L.drift_int K hA a ht.le hu),
        L.flow K A ht.le hg]
      simp only [L.ticks_last hj' h₀,Finset.sum_add_distrib]
      linarith only [hprev,hdrop]
    · have he (k) : ¬ (a.2 k).2 < u := fun hk => hn ⟨k,(mem _ _).mpr hk⟩
      rw [L.flow K A hu₀ (fun k hk => False.elim (he k hk)),L.empty_past _ _ he]
      have hz (i) (f : ℝ → Rain → ℝ) : L.ticks i f u a = 0 := by
        simp [ticks,mem_Ioo,he]
      simp only [hz,Finset.sum_const_zero]
      linarith

end Targets
end RsaFormal.ForceFront.Late
