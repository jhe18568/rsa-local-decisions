import SoftShelteringPoissonRain.DiskDecision.SingleMarks

/-! # Common labels really are shared when recording a competing pair -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {X : Sky} {z p q : Point} {t r s h u δ : ℝ} {a b : Triple} {w v : Weights}

theorem separated_mark (hr : RegularRain (arena z) plane (X ∩ space plane))
    (hp : Peak z (before t X) p r a w) (hq : Peak z (before t X) q s b v)
    (hh : r ≤ 1+h) (hs : s ≤ 1+h) (hd : δ ≤ euclid p q) :
    possibleReport (twoPeaks δ (widths2 (2*h) (2*h))) z X := by
  obtain ⟨A,hA,h₁⟩ := hp.recordable
  obtain ⟨B,hB,h₂⟩ := hq.recordable
  apply record _ hr (hA.union hB)
  intro n f y hf he
  obtain ⟨l,hl⟩ := hp.place h₁ (subset_union_left.trans hf) he
  obtain ⟨m,hm⟩ := hq.place h₂ (subset_union_right.trans hf) he
  apply mem_iUnion.mpr
  refine ⟨l,mem_iUnion.mpr ⟨m,fun _ hc hsp => ⟨⟨⟨hl.locus_mem hc hsp,hm.locus_mem hc hsp⟩,?_⟩,
    fits_prepend.mpr ⟨hm.radius_width (hq.excess hs),fun _ => hl.radius_width (hp.excess hh)⟩⟩⟩⟩
  change δ ≤ euclid (pole l (coords z f)) (pole m (coords z f))
  rwa [hl.at_pole,hm.at_pole,dist_shift]

theorem place_common {n : ℕ} {x : Table (Fin n)} {l m : Face (Fin n)}
    (hp : Placed x z p r a w l) (hq : Placed x z q s b v m) (hd : p ≠ q)
    (he : a 0 = b 0) (he' : a 1 = b 1) :
    ∃ m', Shared l m' ∧ Placed x z q s b v m' := by
  let m' : Face (Fin n) := ![l 0,l 1,m 2]
  have heq : x ∘ m' = x ∘ m := by
    funext i
    fin_cases i
    · exact (hp.label 0).trans (by rw [he]; exact (hq.label 0).symm)
    · exact (hp.label 1).trans (by rw [he']; exact (hq.label 1).symm)
    · rfl
  have hh : Placed x z q s b v m' := by
    exact ⟨fun i => (congrFun heq i).trans (hq.label i),by rw [heq]; exact hq.frame,
      hq.range,hq.clear⟩
  refine ⟨m',⟨rfl,rfl,?_⟩,hh⟩
  intro hn
  have ht : m' = l := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact hn.symm
  have hu := hh.at_pole
  rw [ht,hp.at_pole] at hu
  exact hd (sub_left_inj.mp hu)

/-- A fourfold separation bin has a common principal width. -/
def jointWidth (h u : ℝ) := min (3*u) (72*h/u)

def closeIndex (h u : ℝ) := widths3 (3*u) (jointWidth h u) (2*h)

def nearIndex (h u : ℝ) := widths4 (3*u) (2*u) (jointWidth h u) (2*h)

theorem merge_mark (hr : RegularRain (arena z) plane (X ∩ space plane))
    (hp : Peak z (before t X) p r a w) (hq : Peak z (before t X) q s b v)
    (hh : r ≤ 1+h) (hs : s ≤ 1+h) (hd : euclid p q ∈ Ioc (u/4) u)
    (hu : u ≤ 1/100) (hpq : p ≠ q) :
    possibleReport (closePair (closeIndex h u)) z X ∧
    (offset z p ≤ u → possibleReport (closeGround (nearIndex h u)) z X) := by
  have hd' : 0 < euclid p q := (euclid_nn _ _).lt_of_ne (Ne.symm (mt zero_iff.mp hpq))
  have hu' := hd'.trans_le hd.2
  have ht : RegularRain (arena z) plane (before t X) := hr.sub inter_subset_left
  obtain ⟨i,j,k,o,hij,hko,hik,hjo,ha,ha',hb⟩ := hp.coalescing ht hq hpq
    (u := euclid p q) ⟨by linarith,le_rfl⟩ (hd.2.trans hu) hh hs
  obtain ⟨e,he,he'⟩ := ordered_pair hij
  obtain ⟨g,hg,hg'⟩ := ordered_pair hko
  have hw : |altitude p (a i) (a j) + altitude q (a i) (a j)| ≤ jointWidth h u := by
    refine le_min (ha'.trans (by linarith [hd.2])) (ha.trans ?_)
    rw [← mul_div_assoc,div_le_div_iff₀ hd' hu']
    have h₀ : 0 < h := by linarith [hp.high]
    nlinarith [hd.1]
  obtain ⟨A,hA,h₁⟩ := hp.recordable
  obtain ⟨B,hB,h₂⟩ := hq.recordable
  have hm (n) (f : RowT n) (hf : A ∪ B ⊆ range f)
      (h' : ∀ i, f i ∈ winnersAt (arena z) (before t X)) :
      ∃ l m : Face (Fin n), Shared l m ∧
        Placed (coords z f) z p r (a ∘ e) (w ∘ e) l ∧
        Placed (coords z f) z q s (b ∘ g) (v ∘ g) m ∧
        |heightScore l (coords z f)-0| ≤ 3*u ∧
        fitsBox (mergeTests l m) mergeAim (widths2 (jointWidth h u) (2*h)) (coords z f) := by
    obtain ⟨l,hl⟩ := hp.place h₁ (subset_union_left.trans hf) h'
    obtain ⟨m,hm⟩ := hq.place h₂ (subset_union_right.trans hf) h'
    have hl' := hl.permute e
    obtain ⟨m',hc,hm'⟩ := place_common hl' (hm.permute g) hpq
      (by simp [he,hg,hik]) (by simp [he',hg',hjo])
    refine ⟨_,_,hc,hl',hm',?_,fits_prepend.mpr ⟨?_,fun _ => hl'.radius_width (hp.excess hh)⟩⟩
    · rw [sub_zero,hl'.height,Function.comp_apply,Function.comp_apply,he,he']
      linarith [hd.2]
    · simp only [sub_zero,sumScore,hl'.height,hm'.height,Function.comp_apply,he,he',hg,hg',
        ← hik,← hjo]
      exact hw
  constructor
  · apply record _ hr (hA.union hB)
    intro n f _ hf h'
    obtain ⟨l,m,hc,hl,hm,ha,hb⟩ := hm n f hf h'
    exact mem_iUnion.mpr ⟨⟨(l,m),hc⟩,fun _ ha' hs' =>
      ⟨⟨hl.locus_mem ha' hs',hm.locus_mem ha' hs'⟩,fits_prepend.mpr ⟨ha,hb⟩⟩⟩
  · intro hground
    apply record _ hr (hA.union hB)
    intro n f _ hf h'
    obtain ⟨l,m,hc,hl,hm,ha,hb⟩ := hm n f hf h'
    exact mem_iUnion.mpr ⟨⟨(l,m),hc⟩,fun _ ha' hs' =>
      ⟨⟨hl.locus_mem ha' hs',hm.locus_mem ha' hs'⟩,
        fits_prepend.mpr ⟨ha,fits_prepend.mpr ⟨hl.ground_width hp.loc hground,hb⟩⟩⟩⟩

end RsaFormal.ForceFront.DiskDecision
