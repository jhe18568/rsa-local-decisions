import SoftShelteringPoissonRain.DiskDecision.Marks

/-! # Single-peak tests with an arbitrary chosen chord and prescribed ground point -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {X : Sky} {z p : Point} {t r h u b : ℝ} {a : Triple} {w : Weights}

theorem ordered_pair {i j : Fin 3} (h : i ≠ j) :
    ∃ e : Fin 3 ≃ Fin 3, e 0 = i ∧ e 1 = j := by
  let f := Equiv.swap 0 i
  have h₀ : f 0 = i := Equiv.swap_apply_left _ _
  have hn : i ≠ f 1 := by rw [← h₀]; exact f.injective.ne (by decide)
  refine ⟨f.trans (Equiv.swap (f 1) j),?_,Equiv.swap_apply_left _ _⟩
  rw [Equiv.trans_apply,h₀,Equiv.swap_apply_of_ne_of_ne hn h]

theorem Support.permute (hp : Support p r a w) (e : Fin 3 ≃ Fin 3) :
    Support p r (a ∘ e) (w ∘ e) := by
  refine ⟨fun i => hp.radial _,fun _ _ h => hp.sep _ _ (e.injective.ne h),
    fun _ => hp.nn _,(e.sum_comp w).trans hp.mass,?_⟩
  exact (e.sum_comp (fun i => w i • a i)).trans hp.center

theorem Placed.permute {n : ℕ} {x : Table (Fin n)} {l : Face (Fin n)}
    (hp : Placed x z p r a w l) (e : Fin 3 ≃ Fin 3) :
    Placed x z p r (a ∘ e) (w ∘ e) (l ∘ e) :=
  ⟨fun i => hp.label (e i),hp.frame.permute e,hp.range,hp.clear⟩

theorem Peak.excess (hp : Peak z X p r a w) (hh : r ≤ 1+h) : |r-1| ≤ h := by
  rw [abs_of_pos (sub_pos.mpr hp.high)]
  linarith

theorem Peak.single_mark (hr : RegularRain (arena z) plane (X ∩ space plane))
    (hp : Peak z (before t X) p r a w) (hh : r ≤ 1+h) :
    possibleReport (onePeak (oneRow (2*h))) z X := by
  obtain ⟨Y,hy,hl⟩ := hp.recordable
  suffices ∃ q ∈ Y, (∀ r ∈ Y, r.2 ≤ q.2) ∧ Mention (onePeak (oneRow (2*h))) z X q by
    obtain ⟨q,_,_,hm⟩ := this
    exact ⟨q,hm⟩
  apply hy.report hr
  intro n q y hs hu
  obtain ⟨l,hp'⟩ := hp.place hl hs hu
  exact mem_iUnion.mpr ⟨l,fun _ hc he =>
    ⟨hp'.locus_mem hc he,fun _ => hp'.radius_width (hp.excess hh)⟩⟩

def widths2 (u h : ℝ) := prepend u (oneRow h)
def widths3 (b u h : ℝ) := prepend b (widths2 u h)
def widths4 (s b u h : ℝ) := prepend s (widths3 b u h)

theorem record (F : Query) {Y : Sky} (hr : RegularRain (arena z) plane (X ∩ space plane))
    (hy : Recordable z t X Y)
    (he : ∀ n (q : RowT n) (y : Fin n), Y ⊆ range q →
      (∀ i, q i ∈ winnersAt (arena z) (before t X)) → coords z q ∈ F n y) :
    possibleReport F z X := by
  obtain ⟨q,_,_,hh⟩ := hy.report hr he
  exact ⟨q,hh⟩

theorem Peak.ground_mark (hr : RegularRain (arena z) plane (X ∩ space plane))
    (hp : Peak z (before t X) p r a w) (hh : r ≤ 1+h) (hu : offset z p ≤ u) :
    possibleReport (nearGround (widths2 (2*u) (2*h))) z X := by
  obtain ⟨Y,hy,hl⟩ := hp.recordable
  apply record _ hr hy
  intro n q y hs he
  obtain ⟨l,hp'⟩ := hp.place hl hs he
  exact mem_iUnion.mpr ⟨l,fun _ hc hf => ⟨hp'.locus_mem hc hf,
    fits_prepend.mpr ⟨hp'.ground_width hp.loc hu,fun _ => hp'.radius_width (hp.excess hh)⟩⟩⟩

theorem Peak.flat_mark (hr : RegularRain (arena z) plane (X ∩ space plane))
    (hp : Peak z (before t X) p r a w) (hh : r ≤ 1+h)
    {i j} (hij : i ≠ j) (hb : |altitude p (a i) (a j)| ≤ b) :
    possibleReport (nearlyFlat (widths2 b (2*h))) z X := by
  obtain ⟨Y,hy,hl⟩ := hp.recordable
  obtain ⟨e,h₀,h₁⟩ := ordered_pair hij
  apply record _ hr hy
  intro n q y hs he
  obtain ⟨l,hp'⟩ := hp.place hl hs he
  have h := hp'.permute e
  apply mem_iUnion.mpr
  refine ⟨l ∘ e,fun _ hc hf => ⟨h.locus_mem hc hf,
    fits_prepend.mpr ⟨?_,fun _ => h.radius_width (hp.excess hh)⟩⟩⟩
  rwa [sub_zero,h.height,Function.comp_apply,Function.comp_apply,h₀,h₁]

theorem Peak.cross_mark (hr : RegularRain (arena z) plane (X ∩ space plane))
    (hp : Peak z (before t X) p r a w) (hh : r ≤ 1+h) (hu : offset z p ≤ u)
    {i j} (hij : i ≠ j) (hb : |altitude p (a i) (a j)| ≤ b) :
    possibleReport (flatCross (widths3 (2*u) b (2*h))) z X := by
  obtain ⟨Y,hy,hl⟩ := hp.recordable
  obtain ⟨e,h₀,h₁⟩ := ordered_pair hij
  apply record _ hr hy
  intro n q y hs he
  obtain ⟨l,hp'⟩ := hp.place hl hs he
  have h := hp'.permute e
  apply mem_iUnion.mpr
  refine ⟨l ∘ e,fun _ hc hf => ⟨h.locus_mem hc hf,
    fits_prepend.mpr ⟨h.ground_width hp.loc hu,
      fits_prepend.mpr ⟨?_,fun _ => h.radius_width (hp.excess hh)⟩⟩⟩⟩
  rwa [sub_zero,h.height,Function.comp_apply,Function.comp_apply,h₀,h₁]

end RsaFormal.ForceFront.DiskDecision
