import SoftShelteringPoissonRain.DiskDecision.RadiusPair

/-! # Two separated test radii retain both dimensions, including the equality boundary -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {ι : Type} [Fintype ι] {x : Table ι} {p q : Point} {w v : ι → ℝ}
  {i j k : ι}

def EmptyAt (x : Table ι) (p : Point) := ∀ i, 1 ≤ euclid p (x i)

omit [Fintype ι] in
theorem EmptyAt.ne (hp : EmptyAt x p) (i) : x i ≠ p := by
  intro he
  have hi := hp i
  rw [he,zero_dist] at hi
  norm_num at hi

theorem Radial.off (h : Radial x p w) (hi : euclid p (x i) ≠ 1) : w i = 0 :=
  by_contra (fun he => hi (h.unit _ he))

theorem no_exclusives (hs : Spaced x) (hd : p ≠ q)
    (hp : EmptyAt x p) (hq : EmptyAt x q) (hw : Radial x p w) (hv : Radial x q v)
    (hf : ∀ i, w i ≠ 0 → v i = 0 → Forced x p j i)
    (hg : ∀ i, v i ≠ 0 → w i = 0 → Forced x q j i) : False := by
  obtain ⟨i,hi,hi'⟩ := hw.spare hd
  obtain ⟨k,hk,hk'⟩ := hv.spare hd.symm
  have h₁ := hf i hi (hv.off hi')
  have h₂ := hg k hk (hw.off hk')
  have hex (l) (hl : w l ≠ 0) (hn : l ≠ i) : v l ≠ 0 :=
    fun he => hn (Forced.unique hs.injective (hw.unit l hl) (hw.unit i hi) (hf l hl he) h₁)
  have hex' (l) (hl : v l ≠ 0) (hn : l ≠ k) : w l ≠ 0 :=
    fun he => hn (Forced.unique hs.injective (hv.unit l hl) (hv.unit k hk) (hg l hl he) h₂)
  obtain ⟨a,ha,hai⟩ := hw.not_single i
  have hv' := hex a ha hai
  have hak : a ≠ k := fun e => (show w k ≠ 0 from e ▸ ha) (hw.off hk')
  have hu := hw.unit a ha
  have hu' := hv.unit a hv'
  by_cases h : ∃ b, w b ≠ 0 ∧ v b ≠ 0 ∧ b ≠ a
  · obtain ⟨b,hb,hb',hn⟩ := h
    have hh := circle_distance hu (hw.unit b hb) hu' (hv.unit b hb') (hs _ _ hn)
    exact forced_separated hs hh (show i ≠ k by rintro rfl; exact hi (hw.off hk')) (hw.unit _ hi)
      (hv.unit _ hk) (hp k) (hq i) hk' hi' h₁ h₂
  · push Not at h
    have he (l) (hl : w l ≠ 0) : l = a ∨ l = i :=
      or_iff_not_imp_right.mpr fun hn => h l hl (hex l hl hn)
    have he' (l) (hl : v l ≠ 0) : l = a ∨ l = k :=
      or_iff_not_imp_right.mpr fun hn => h l (hex' l hl hn) hl
    exact hd (both_diameters (hw.diameter hs.injective hi ha hai he)
      (hv.diameter hs.injective hk hv' hak he') hu hu' h₁ h₂)

variable [LinearOrder ι] {E : Edges ι}

theorem radii_independent (h : Contact x E) (hs : Spaced x) (hc : (heads E).card ≤ 1)
    (hd : p ≠ q) (hp : EmptyAt x p) (hq : EmptyAt x q)
    (hw : Radial x p w) (hv : Radial x q v) :
    radiusRow x q v ∉ Submodule.span ℝ (insert (radiusRow x p w) (rows x E)) := by
  intro he
  obtain ⟨t,u,hu,he⟩ := Submodule.mem_span_insert.mp he
  have ht : t ≠ 0 := by
    intro he'
    rw [he',zero_smul,zero_add] at he
    exact radius_independent h (by omega) hv hq.ne (he.symm ▸ hu)
  have hl (i) (hi : v i ≠ 0) (hi' : w i = 0) : u i = v i • (x i-q) := by
    have he' := congrFun he i
    simpa [radiusRow,hi'] using he'.symm
  rcases (heads E).eq_empty_or_nonempty with hem|⟨j,hj⟩
  · obtain ⟨i,hi,hi'⟩ := hv.spare hd.symm
    obtain ⟨f,hf,rfl⟩ := stress_of_mem hu
    have hf' (k) : f i k = 0 := by
      by_contra hn
      have hh := supported_stress h hf
      simpa [hem] using (hh.2 i k hn).2
    exact hv.nonzero hi ((hl i hi (hw.off hi')).symm.trans (by simp [loads,hf']))
  · have ho := one_head hc hj
    apply no_exclusives (j := j) hs hd hp hq hw hv
    · intro i hi hi'
      apply transmitted h ho (hp.ne j) hu (hw.unit i hi) (mul_ne_zero (neg_ne_zero.mpr ht) hi)
      have he' := congrFun he i
      rw [Pi.add_apply,Pi.smul_apply,radiusRow,radiusRow,hi',zero_smul] at he'
      rw [mul_smul,neg_smul]
      exact eq_neg_of_add_eq_zero_right he'.symm
    · exact fun i hi hi' => transmitted h ho (hq.ne j) hu (hv.unit i hi) hi (hl i hi hi')

theorem separated_rank (h : Contact x E) (hs : Spaced x)
    (hd : p ≠ q) (hp : EmptyAt x p) (hq : EmptyAt x q)
    (hw : Radial x p w) (hv : Radial x q v) :
    weight E + 2 + min (heads E).card 1 ≤
      rowRank (insert (radiusRow x q v) (insert (radiusRow x p w) (rows x E))) := by
  have hr := radius_rank h hw hp.ne
  by_cases hc : (heads E).card ≤ 1
  · have he := rank_step (radii_independent h hs hc hd hp hq hw hv)
    omega
  · have he := rank_mono (subset_insert (radiusRow x q v) (insert (radiusRow x p w) (rows x E)))
    omega

end RsaFormal.ForceFront.DiskDecision
