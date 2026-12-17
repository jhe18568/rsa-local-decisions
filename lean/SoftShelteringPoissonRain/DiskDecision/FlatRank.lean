import SoftShelteringPoissonRain.DiskDecision.Diameter

/-! # A transverse chord at a single flat peak survives the one-star quotient -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {ι : Type} [Fintype ι] [LinearOrder ι] {E : Edges ι} {x : Table ι}
  {p : Point} {i j k l o : ι} {w : ι → ℝ} {v : Table ι}

omit [Fintype ι] in
theorem small_star (hc : (heads E).card ≤ 1) (i : ι) : ∃ o, Only E o := by
  rcases (heads E).eq_empty_or_nonempty with he|⟨o,ho⟩
  · exact ⟨i,fun e h => (Finset.notMem_empty _ (he ▸ head_mem h)).elim⟩
  · exact ⟨o,one_head hc ho⟩

theorem plus_rank (h : Contact x E) (hr : Radial x p w) (hp : EmptyAt x p)
    (hv : ∀ o, Only E o → v ∉ Submodule.span ℝ (insert (radiusRow x p w) (rows x E))) :
    weight E + 2 + min (heads E).card 1 ≤
      rowRank (insert v (insert (radiusRow x p w) (rows x E))) := by
  have hl := radius_rank h hr hp.ne
  by_cases hc : (heads E).card ≤ 1
  · obtain ⟨i,_⟩ := hr.some_weight
    obtain ⟨o,ho⟩ := small_star hc i
    have he := rank_step (hv o ho)
    omega
  · have he := rank_mono (subset_insert v (insert (radiusRow x p w) (rows x E)))
    omega

theorem leaf_zero (h : Contact x E) (ho : Only E o)
    (hi : ¬ (i = o ∨ euclid (x i) (x o) = 1)) {u} (hu : u ∈ Submodule.span ℝ (rows x E)) :
    u i = 0 := by
  obtain ⟨t,ht,hh⟩ := on_leaf h ho hu (fun e => hi (.inl e))
  rw [ht,show t = 0 from by_contra fun hn => hi (.inr (hh hn)),zero_smul]

omit [Fintype ι] [LinearOrder ι] in
theorem Flat.detached (hf : Flat x p i j k) (hp : EmptyAt x p) (o) :
    ¬ (i = o ∨ euclid (x i) (x o) = 1) ∨ ¬ (j = o ∨ euclid (x j) (x o) = 1) := by
  by_contra! hn
  have hd := hf.opp.distance hf.first
  rcases hn with ⟨rfl|hi,rfl|hj⟩
  · exact hf.ij rfl
  · rw [euclid_sym] at hj
    linarith
  · linarith
  · exact hp.ne _ (hf.opp.unique hf.first ((euclid_sym _ _).trans hi)
      ((euclid_sym _ _).trans hj))

theorem flat_rank (h : Contact x E) (hf : Flat x p i j k) (hp : EmptyAt x p)
    {c : ℝ} (hc : c ≠ 0) :
    weight E + 2 + min (heads E).card 1 ≤
      rowRank (insert (c • arm x i j k) (insert (radiusRow x p (ends i j)) (rows x E))) := by
  apply plus_rank h hf.radial hp
  intro o ho he
  obtain ⟨t,u,hu,he⟩ := Submodule.mem_span_insert.mp he
  rcases hf.detached hp o with hi|hj
  · have hh := congrFun he i
    rw [Pi.smul_apply,hf.at_first,Pi.add_apply,Pi.smul_apply,leaf_zero h ho hi hu,add_zero,
      radiusRow] at hh
    apply hf.transverse h.inj (c⁻¹*(t*ends i j i))
    rw [mul_smul,mul_smul,← hh,inv_smul_smul₀ hc]
  · have hh := congrFun he j
    rw [Pi.smul_apply,hf.at_second,Pi.add_apply,Pi.smul_apply,leaf_zero h ho hj hu,add_zero,
      radiusRow] at hh
    apply hf.flip.transverse h.inj (c⁻¹*(t*ends i j j))
    rw [mul_smul,mul_smul,← hh,inv_smul_smul₀ hc]

end RsaFormal.ForceFront.DiskDecision
