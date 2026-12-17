import SoftShelteringPoissonRain.DiskDecision.RankVolume

/-! # Uniform positional volume estimates for every sufficiently narrow band -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

open scoped Topology
variable {ι α : Type} [Fintype ι] [Fintype α] [LinearOrder ι]
  {K S T : Set (Table ι)} {D : ℝ} {c w : α → ℝ} {C C' : ℝ≥0∞}
  {f : α → Table ι → ℝ} {need : Edges ι → ℕ}

theorem BudgetOn.mono (h : BudgetOn f need D S C c w) (hs : T ⊆ S) :
    BudgetOn f need D T C c w :=
  fun d hd L A ha => h d hd L A (ha.trans hs)

theorem BudgetOn.union (h : BudgetOn f need D S C c w) (h' : BudgetOn f need D T C' c w) :
    BudgetOn f need D (S ∪ T) (C+C') c w := by
  intro d hd L A ha he
  have hl := h d hd L (A ∩ S) inter_subset_right (fun _ h => he _ h.1)
  have hr := h' d hd L (A ∩ T) inter_subset_right (fun _ h => he _ h.1)
  have hh : volume A ≤ volume (A ∩ S) + volume (A ∩ T) := by
    refine le_trans ?_ (measure_union_le _ _)
    apply measure_mono
    exact fun _ h => (ha h).imp (fun hs => ⟨h,hs⟩) (fun ht => ⟨h,ht⟩)
  refine (mul_le_mul_left hh _).trans ?_
  rw [add_mul,add_mul]
  exact add_le_add hl hr

def Priced (K : Set (Table ι)) (f : α → Table ι → ℝ) (c : α → ℝ) (need : Edges ι → ℕ)
    (D : ℝ) :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ w, (∀ i, w i ≤ ε) → BudgetOn f need D K C c w

theorem Priced.union (hs : Priced S f c need D) (ht : Priced T f c need D) :
    Priced (S ∪ T) f c need D := by
  obtain ⟨a,ha,u,hu,h⟩ := hs
  obtain ⟨b,hb,v,hv,h'⟩ := ht
  exact ⟨min a b,lt_min ha hb,u+v,ENNReal.add_ne_top.mpr ⟨hu,hv⟩,fun w hw =>
    (h w fun i => (hw i).trans (min_le_left _ _)).union
      (h' w fun i => (hw i).trans (min_le_right _ _))⟩

/-- The ranks are required only on the compact limiting locus. The
resulting constant is uniform in all band widths, all assignments of
contact depths and every truncation level, with no regularity required
of the subset A being charged. -/
theorem compact_rank_volume (hk : IsCompact K) (hD : 0 ≤ D)
    (hf : ∀ x ∈ K, ∀ i, ContDiffAt ℝ 1 (f i) x)
    (hr : ∀ x ∈ K, (∀ i, f i x = c i) → Function.Injective x ∧ rankBudget f need x) :
    Priced K f c need D := by
  refine hk.induction_on (p := fun S => Priced S f c need D) ?_ ?_
    (fun _ _ => Priced.union) ?_
  · refine ⟨1,zero_lt_one,0,ENNReal.zero_ne_top,?_⟩
    intro w _ d _ L A ha _
    simp [eq_empty_of_subset_empty ha]
  · rintro S T hst ⟨ε,hε,C,hC,h⟩
    exact ⟨ε,hε,C,hC,fun w hw => (h w hw).mono hst⟩
  · intro x hx
    by_cases he : ∀ i, f i x = c i
    · obtain ⟨hi,hb⟩ := hr x hx he
      obtain ⟨s,hs,C,hC,hh⟩ := local_rank_volume hi (hf x hx) hD hb
      exact ⟨s,mem_nhdsWithin_of_mem_nhds hs,1,zero_lt_one,C,hC,fun w _ => hh c w⟩
    push Not at he
    obtain ⟨i,hi⟩ := he
    have ht : 0 < |f i x - c i| := abs_pos.mpr (sub_ne_zero.mpr hi)
    obtain ⟨ε,hε,he⟩ := exists_between ht
    let U := {y | ε < |f i y - c i|}
    have hu : U ∈ 𝓝 x := ((hf x hx i).continuousAt.sub continuousAt_const).abs.eventually
      (lt_mem_nhds he)
    refine ⟨U,mem_nhdsWithin_of_mem_nhds hu,ε,hε,0,ENNReal.zero_ne_top,?_⟩
    intro w hw d _ L A ha hh
    have he' : A = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
      (show ε < |f i y - c i| from ha hy).not_ge (((hh y hy).1 i).trans (hw i))
    simp [he']

end RsaFormal.ForceFront.DiskDecision
