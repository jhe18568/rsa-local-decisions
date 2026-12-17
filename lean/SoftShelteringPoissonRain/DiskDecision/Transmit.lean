import SoftShelteringPoissonRain.DiskDecision.ExtraHead

/-! # Transmission of a nonzero radial load through a single star -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {ι : Type} {x : Table ι} {p : Point} {i j k : ι}

def Forced (x : Table ι) (p : Point) (j i : ι) := i = j ∨ Opp (x i) p (x j)

theorem Forced.distance (h : Forced x p j i) (hi : euclid p (x i) = 1) :
    (i = j ∧ euclid p (x j) = 1) ∨ (Opp (x i) p (x j) ∧ euclid p (x j) = 2) := by
  rcases h with h|h
  · exact .inl ⟨h,h ▸ hi⟩
  · exact .inr ⟨h,h.distance ((euclid_sym _ _).trans hi)⟩

theorem Forced.unique (hin : Function.Injective x)
    (hi : euclid p (x i) = 1) (hk : euclid p (x k) = 1)
    (h : Forced x p j i) (h' : Forced x p j k) : i = k := by
  rcases h.distance hi with ⟨rfl,hh⟩|⟨h,hh⟩ <;>
    rcases h'.distance hk with ⟨he,he'⟩|⟨he,he'⟩
  · exact he.symm
  · linarith
  · linarith
  · apply hin
    have hu : (2:ℝ) • x i = (2:ℝ) • x k := by
      have hm (a b c : Point) (hf : Opp a b c) : (2:ℝ) • a = b + c := by
        have hl := congrArg Prod.fst hf
        have hr := congrArg Prod.snd hf
        ext <;> simp at hl hr ⊢ <;> linarith
      exact (hm _ _ _ h).trans (hm _ _ _ he).symm
    exact smul_right_injective _ (by norm_num : (2:ℝ) ≠ 0) hu

variable [Fintype ι] [LinearOrder ι] {E : Edges ι} {w : ι → ℝ} {u : Table ι}

def Only (E : Edges ι) (j : ι) := ∀ e ∈ E, e.2 = j

omit [Fintype ι] in
theorem one_head (hn : (heads E).card ≤ 1) (hj : j ∈ heads E) : Only E j :=
  fun _ he => Finset.card_le_one.mp hn _ (head_mem he) _ hj

theorem on_leaf (h : Contact x E) (ho : Only E j)
    (hu : u ∈ Submodule.span ℝ (rows x E)) (hne : i ≠ j) :
    ∃ t : ℝ, u i = t • (x i-x j) ∧ (t ≠ 0 → euclid (x i) (x j) = 1) := by
  obtain ⟨f,hf,rfl⟩ := stress_of_mem hu
  have hs := supported_stress h hf
  have hi (k) (hk : f i k ≠ 0) : k = j :=
    (hf.2 i k hk).elim (fun he => ho _ he) (fun he => (hne (ho _ he)).elim)
  refine ⟨f i j,?_,fun ht => (hs.2 _ _ ht).1⟩
  exact Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun k _ hn => by
    rw [show f i k = 0 from by_contra (fun hm => hn (hi k hm)),zero_smul]

theorem transmitted (h : Contact x E) (ho : Only E j) (hp : x j ≠ p)
    (hu : u ∈ Submodule.span ℝ (rows x E)) (hi : euclid p (x i) = 1)
    {c : ℝ} (hc : c ≠ 0) (he : u i = c • (x i-p)) : Forced x p j i := by
  by_cases hne : i = j
  · exact .inl hne
  obtain ⟨t,ht,hd⟩ := on_leaf h ho hu hne
  have hm : t ≠ 0 := by
    intro hz
    rw [hz,zero_smul,he] at ht
    have hf := sub_eq_zero.mp ((smul_eq_zero.mp ht).resolve_left hc)
    rw [hf,zero_dist] at hi
    norm_num at hi
  refine .inr (unit_collinear ((euclid_sym _ _).trans hi) (hd hm) hp.symm ?_)
  have hl : c • (x i-p) + (-t) • (x i-x j) = 0 := by
    rw [← he,ht,neg_smul,add_neg_cancel]
  have hd' := two_forces hc hl
  simp [det] at hd' ⊢
  linarith only [hd']

/-- For one star it suffices to check that its head is not at p.
Other labels may have entered the old circle. -/
theorem last_independent (h : Contact x E) (ho : Only E j) (hp : x j ≠ p)
    (hr : Radial x p w) : radiusRow x p w ∉ Submodule.span ℝ (rows x E) := by
  intro he
  obtain ⟨i,hi⟩ := hr.some_weight
  obtain ⟨k,hk,hki⟩ := hr.not_single i
  exact hki (Forced.unique h.inj (hr.unit k hk) (hr.unit i hi)
    (transmitted h ho hp he (hr.unit k hk) hk rfl)
    (transmitted h ho hp he (hr.unit i hi) hi rfl))

end RsaFormal.ForceFront.DiskDecision
