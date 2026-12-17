import SoftShelteringPoissonRain.DiskDecision.FlatRank

/-! # Independent replacement rows when two radii coalesce -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {ι : Type} [Fintype ι] {x : Table ι} {p : Point} {i j k l : ι} {c d : ℝ}

def pairRow (x : Table ι) (i j k l : ι) (c d : ℝ) :=
  c • arm x i j k + d • arm x i j l

omit [Fintype ι] in
theorem Flat.radial_zero (hf : Flat x p i j k) : radiusRow x p (ends i j) k = 0 := by
  simp [radiusRow,ends,hf.ik.symm,hf.jk.symm]

theorem at_thirds (ha : Flat x p i j k) (hb : Flat x p i j l) (hn : k ≠ l) :
    pairRow x i j k l c d k = (c*2) • (x k-p) ∧
    pairRow x i j k l c d l = (d*2) • (x l-p) := by
  simp [pairRow,ha.at_third,hb.at_third,hb.off_third ha.ik.symm ha.jk.symm hn,
    ha.off_third hb.ik.symm hb.jk.symm hn.symm,mul_smul]

omit [Fintype ι] in
theorem Flat.third_ne (hf : Flat x p i j k) : x k - p ≠ 0 := by
  intro hh
  have he := hf.third
  rw [sub_eq_zero.mp hh,zero_dist] at he
  norm_num at he

theorem merge_auxiliary (ha : Flat x p i j k) (hb : Flat x p i j l)
    (hn : k ≠ l) (hc : c ≠ 0) (hd : d ≠ 0) :
    c • arm x i j k ∉ Submodule.span ℝ
      (insert (pairRow x i j k l c d) {radiusRow x p (ends i j)}) := by
  intro he
  obtain ⟨t,u,hu,he⟩ := Submodule.mem_span_insert.mp he
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hu
  have hl := (at_thirds (c := c) (d := d) ha hb hn).2
  have h₁ := congrFun he l
  rw [Pi.smul_apply,ha.off_third hb.ik.symm hb.jk.symm hn.symm,Pi.add_apply,Pi.smul_apply,
    Pi.smul_apply,hb.radial_zero,smul_zero,smul_zero,add_zero,hl] at h₁
  have ht := (smul_eq_zero.mp h₁.symm).resolve_right
    (smul_ne_zero (mul_ne_zero hd (by norm_num : (2:ℝ) ≠ 0)) hb.third_ne)
  have h₂ := congrFun he k
  rw [Pi.smul_apply,ha.at_third,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    ha.radial_zero,smul_zero,add_zero,ht,zero_smul] at h₂
  exact smul_ne_zero hc (smul_ne_zero (by norm_num : (2:ℝ) ≠ 0) ha.third_ne) h₂

variable [LinearOrder ι] {E : Edges ι}

theorem merge_rank (h : Contact x E) (ha : Flat x p i j k) (hb : Flat x p i j l)
    (hn : k ≠ l) (hp : EmptyAt x p) (hc : c ≠ 0) (hd : d ≠ 0) :
    weight E + 2 + min (heads E).card 1 ≤ rowRank
      (insert (pairRow x i j k l c d) (insert (radiusRow x p (ends i j)) (rows x E))) := by
  apply plus_rank h ha.radial hp
  intro o ho he
  obtain ⟨t,u,hu,he⟩ := Submodule.mem_span_insert.mp he
  obtain ⟨hk,hl⟩ := at_thirds (c := c) (d := d) ha hb hn
  have h₁ := congrFun he k
  rw [hk,Pi.add_apply,Pi.smul_apply,ha.radial_zero,smul_zero,zero_add] at h₁
  have h₂ := congrFun he l
  rw [hl,Pi.add_apply,Pi.smul_apply,hb.radial_zero,smul_zero,zero_add] at h₂
  have hf := transmitted h ho (hp.ne o) hu ha.third (mul_ne_zero hc (by norm_num)) h₁.symm
  have hg := transmitted h ho (hp.ne o) hu hb.third (mul_ne_zero hd (by norm_num)) h₂.symm
  exact hn (Forced.unique h.inj ha.third hb.third hf hg)

/-- All three replacement rows contribute in the absence of contacts. -/
theorem merge_three (hs : Spaced x) (ha : Flat x p i j k) (hb : Flat x p i j l)
    (hn : k ≠ l) (hp : EmptyAt x p) (hc : c ≠ 0) (hd : d ≠ 0) :
    3 ≤ rowRank (insert (c • arm x i j k)
      (insert (pairRow x i j k l c d) {radiusRow x p (ends i j)})) := by
  have he : Contact x ∅ := ⟨hs.injective,by simp,by simp⟩
  have hm := merge_rank he ha hb hn hp hc hd
  have hz : rows x ∅ = ∅ := by ext; simp [rows]
  rw [hz,insert_empty_eq] at hm
  exact le_trans (by omega) (rank_step (merge_auxiliary ha hb hn hc hd))

end RsaFormal.ForceFront.DiskDecision
