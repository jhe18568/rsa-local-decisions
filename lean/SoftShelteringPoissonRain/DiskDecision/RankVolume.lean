import SoftShelteringPoissonRain.DiskDecision.Scales

/-! # Uniform local band volume from differential rank at a single limiting table -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

open scoped Topology

variable {ι α : Type} [Fintype ι] [Fintype α] [LinearOrder ι]

abbrev Depth (ι : Type) := ι × ι → ℕ

def causalDepth (d : Depth ι) := ∀ e, 0 < d e → e.1 < e.2

def bands (d : Depth ι) (D : ℝ) (y : Table ι) :=
  fitsBox contactScore (fun _ => 1/2) (fun e => D*scale (d e)) y

def rankBudget (f : α → Table ι → ℝ) (need : Edges ι → ℕ) (x : Table ι) :=
  ∀ E, Contact x E → Fintype.card α + need E ≤
    rowRank (range (fun i => grad (f i) x) ∪ rows x E)

variable {x : Table ι} {D : ℝ} {f : α → Table ι → ℝ} {need : Edges ι → ℕ}

theorem deep_contacts (hi : Function.Injective x) (hD : 0 ≤ D) :
    ∃ K : ℕ, ∀ᶠ y in 𝓝 x, ∀ d, causalDepth d → bands d D y →
      ∀ k, K ≤ k → Contact x (layer d k) := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ e : ι × ι, ∀ᶠ y in 𝓝 x,
      |contactScore e y - 1/2| ≤ D * scale n → euclid (x e.1) (x e.2) = 1 := by
    refine eventually_all.mpr fun e => ?_
    by_cases he : euclid (x e.1) (x e.2) = 1
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ _ => he
    have hh : 0 < |contactScore e x - 1/2| := by
      apply abs_pos.mpr
      intro h
      rw [contactScore,energy_sq] at h
      apply he
      rw [← sq_eq_sq₀ (euclid_nn _ _) zero_le_one]
      linarith only [h]
    have hl : Tendsto (fun n => D*scale n) atTop (𝓝 0) := by
      simpa using scale_zero.const_mul D
    filter_upwards [hl.eventually (gt_mem_nhds hh)] with n hn
    have hc : Continuous (fun y => |contactScore e y - 1/2|) :=
      ((contact_smooth e).continuous.sub continuous_const).abs
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hn)] with y hy
    exact fun hm => (hy.not_ge hm).elim
  obtain ⟨K,hK⟩ := h.exists
  refine ⟨K,?_⟩
  filter_upwards [eventually_all.mpr hK] with y hy
  intro d hd hb k hk
  have he (e) (hh : e ∈ layer d k) : k < d e := (Finset.mem_filter.mp hh).2
  exact ⟨hi,fun e hh => hd e (Nat.zero_lt_of_lt (he e hh)),
    fun e hh => hy e ((hb e).trans
      (mul_le_mul_of_nonneg_left (scale_anti (hk.trans (he e hh).le)) hD))⟩

theorem score_rows {E : Edges ι} (h : Contact x E) :
    (fun e => grad (contactScore e) x) '' (E : Set (ι × ι)) = rows x E := by
  apply Set.image_congr
  rintro ⟨i,j⟩ he
  exact contact_grad x (h.time _ he).ne

def BudgetOn (f : α → Table ι → ℝ) (need : Edges ι → ℕ) (D : ℝ)
    (s : Set (Table ι)) (C : ℝ≥0∞) (c w : α → ℝ) :=
  ∀ d : Depth ι, causalDepth d → ∀ L, ∀ A ⊆ s,
    (∀ y ∈ A, fitsBox f c w y ∧ bands d D y) →
    volume A * 16^(demand need d L) ≤ C * costs w

theorem local_rank_volume (hi : Function.Injective x) (hf : ∀ i, ContDiffAt ℝ 1 (f i) x)
    (hD : 0 ≤ D) (hr : rankBudget f need x) :
    ∃ s ∈ 𝓝 x, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ c w, BudgetOn f need D s C c w := by
  let F := fun i => grad (f i) x
  let G := fun e : ι × ι => grad (contactScore e) x
  have hE (E) (he : Contact x E) : Fintype.card α + need E ≤ rowRank (combined F G E) := by
    rw [combined,show G '' (↑E : Set (ι × ι)) = _ from score_rows he]
    exact hr E he
  have h₀ : enoughRows F G ∅ := by
    have hh := hE ∅ ⟨hi,by simp,by simp⟩
    unfold enoughRows; simp only [Finset.card_empty]; omega
  obtain ⟨s,hs,C,hC,hh⟩ := all_selections hf (g := contactScore) (fun e =>
    (contact_smooth e).contDiffAt)
  obtain ⟨K,hK⟩ := deep_contacts hi hD
  let R := (1+ENNReal.ofReal D)^Fintype.card (ι × ι) * 16^(K*capNeed need)
  refine ⟨s ∩ {y | ∀ d, causalDepth d → bands d D y → ∀ k, K ≤ k → Contact x (layer d k)},
    inter_mem hs hK,C*R,ENNReal.mul_ne_top hC (by unfold R; finiteness),?_⟩
  intro c w d hd L A ha hfit
  rcases A.eq_empty_or_nonempty with h|⟨y,hy⟩
  · simp [h]
  have he := (ha hy).2 d hd (hfit y hy).2
  obtain ⟨B,hb,hcost⟩ := pay_after d L K need h₀ (fun k hk => hE _ (he k hk))
  have hu := hh B hb c w (fun _ => 1/2) (fun e => D*scale (d e)) A
    (ha.trans inter_subset_left) hfit
  refine (mul_le_mul_left hu _).trans ?_
  rw [mul_assoc (C*costs w)]
  exact (mul_le_mul_right (absorb_widths D B d hcost) _).trans_eq (by unfold R; ac_rfl)

end RsaFormal.ForceFront.DiskDecision
