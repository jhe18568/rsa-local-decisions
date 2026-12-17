import SoftShelteringPoissonRain.DiskDecision.PairTests

/-! # Keeping a third band small while omitting its width from the first estimate -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

open scoped Topology

variable {ι α : Type} [Fintype ι] [LinearOrder ι] [Fintype α]
  {K S T : Set (Table ι)} {f : α → Table ι → ℝ} {c : α → ℝ}
  {g : Table ι → ℝ} {need : Edges ι → ℕ} {D : ℝ}

def extraBand (K : Set (Table ι)) (g : Table ι → ℝ) (u : ℝ) :=
  K ∩ {x | |g x| ≤ u}

theorem Priced.mono (h : Priced K f c need D) (hs : S ⊆ K) :
    Priced S f c need D := by
  obtain ⟨ε,hε,C,hC,h⟩ := h
  exact ⟨ε,hε,C,hC,fun w hw => (h _ hw).mono hs⟩

theorem Priced.empty : Priced (∅ : Set (Table ι)) f c need D := by
  refine ⟨1,zero_lt_one,0,ENNReal.zero_ne_top,?_⟩
  intro w _ d _ L A ha _
  simp [eq_empty_of_subset_empty ha]

theorem Priced.extra_union {a b}
    (ha : Priced (extraBand S g a) f c need D) (hb : Priced (extraBand T g b) f c need D) :
    Priced (extraBand (S ∪ T) g (min a b)) f c need D := by
  apply (ha.union hb).mono
  rintro x ⟨hs|ht,h⟩
  · exact .inl ⟨hs,(show |g x| ≤ min a b from h).trans (min_le_left a b)⟩
  · exact .inr ⟨ht,(show |g x| ≤ min a b from h).trans (min_le_right a b)⟩

theorem under_extra (hk : IsCompact K) (hD : 0 ≤ D)
    (hf : ∀ x ∈ K, ∀ i, ContDiffAt ℝ 1 (f i) x) (hg : ∀ x ∈ K, ContinuousAt g x)
    (hr : ∀ x ∈ K, g x = 0 → (∀ i, f i x = c i) → Function.Injective x ∧ rankBudget f need x) :
    ∃ u : ℝ, 0 < u ∧ Priced (extraBand K g u) f c need D := by
  refine hk.induction_on (p := fun s => ∃ u : ℝ, 0 < u ∧ Priced (extraBand s g u) f c need D)
    ⟨1,zero_lt_one,Priced.empty.mono inter_subset_left⟩ ?_ ?_ ?_
  · rintro _ _ h ⟨u,hu,hh⟩
    exact ⟨u,hu,hh.mono (inter_subset_inter_left _ h)⟩
  · rintro _ _ ⟨a,ha,h⟩ ⟨b,hb,h'⟩
    exact ⟨min a b,lt_min ha hb,h.extra_union h'⟩
  · intro x hx
    by_cases he : g x = 0
    · by_cases ht : ∀ i, f i x = c i
      · obtain ⟨hi,hb⟩ := hr x hx he ht
        obtain ⟨s,hs,C,hC,hh⟩ := local_rank_volume hi (hf x hx) hD hb
        exact ⟨s,mem_nhdsWithin_of_mem_nhds hs,1,zero_lt_one,1,zero_lt_one,C,hC,
          fun w _ => (hh c w).mono inter_subset_left⟩
      push Not at ht
      obtain ⟨i,hi⟩ := ht
      obtain ⟨ε,hε,he'⟩ := exists_between (abs_pos.mpr (sub_ne_zero.mpr hi))
      let U := {y | ε < |f i y-c i|}
      have hu : U ∈ 𝓝 x := ((hf x hx i).continuousAt.sub continuousAt_const).abs.eventually
        (lt_mem_nhds he')
      refine ⟨U,mem_nhdsWithin_of_mem_nhds hu,1,zero_lt_one,ε,hε,0,ENNReal.zero_ne_top,?_⟩
      intro w hw d _ L A ha hh
      have he'' : A = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
        (show ε < |f i y - c i| from (ha hy).1).not_ge (((hh y hy).1 i).trans (hw i))
      simp [he'']
    · obtain ⟨u,hu,h⟩ := exists_between (abs_pos.mpr he)
      let U := {y | u < |g y|}
      have ht : U ∈ 𝓝 x := (hg x hx).abs.eventually (lt_mem_nhds h)
      exact ⟨U,mem_nhdsWithin_of_mem_nhds ht,u,hu,Priced.empty.mono
        fun y hh => ((show u < |g y| from hh.1).not_ge hh.2).elim⟩

end RsaFormal.ForceFront.DiskDecision
