import SoftShelteringPoissonRain.DiskDecision.Representatives

/-! # A pathwise area bound for the ground points still awaiting a decision -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {z u x y : Point} {X : Sky} {h : ℝ} {P : ↥(holes z X) → Point} {W : Set Point}

theorem strict_transfer (z : Point) (hx : strict u X x) : strict z X x := by
  unfold strict positions
  rw [winners_eq (S := arena z) (U := arena u) rfl]
  exact hx

theorem visible_hole (hx : strict z X x) (hz : euclid x z ≤ 5/2) :
    ∃ D : ↥(holes z X), x ∈ D.val :=
  ⟨⟨hole z X x,x,hx,hz,rfl⟩,mem_connectedComponentIn hx⟩

theorem one_or_two (hp : Represents z X h P) (hx : strict z X x) (hy : strict z X y)
    (hxz : euclid x z ≤ 5/2) (hyz : euclid y z ≤ 5/2)
    (hx' : euclid x u < 1/2) (hy' : 1/2 < euclid y u) :
    (∃ D : ↥(holes z X), u ∈ groundBand (P D) (holeDiam D.val)) ∨
    ∃ D E : ↥(holes z X), D ≠ E ∧ u ∈ groundBand (P D) (euclid (P D) (P E)) := by
  obtain ⟨D,hd⟩ := visible_hole hx hxz
  obtain ⟨E,he⟩ := visible_hole hy hyz
  obtain ⟨_,_,_,ha,_⟩ := hp D
  obtain ⟨_,_,_,hb,_⟩ := hp E
  by_cases h₁ : 1/2 ≤ euclid (P D) u
  · refine .inl ⟨D,?_⟩
    change |euclid (P D) u-1/2| ≤ _
    rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
    linarith only [hx',ha.le_diam ha.member hd,euclid_tri (P D) x u]
  by_cases h₂ : euclid (P E) u ≤ 1/2
  · refine .inl ⟨E,?_⟩
    change |euclid (P E) u-1/2| ≤ _
    rw [abs_of_nonpos (sub_nonpos.mpr h₂)]
    linarith only [hy',hb.le_diam he hb.member,euclid_tri y (P E) u]
  refine .inr ⟨D,E,by rintro rfl; linarith,?_⟩
  change |euclid (P D) u-1/2| ≤ _
  rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h₁))]
  linarith only [h₂,euclid_tri (P E) (P D) u,euclid_sym (P D) (P E)]

theorem ground_cover (hr : RegularRain (arena z) plane X) (hp : Represents z X h P)
    (hw : W ⊆ roundDisk z 1) :
    {u | test u true X} ∩ W ⊆
      (⋃ D, groundBand (P D) (holeDiam D.val)) ∪
      (⋃ D, ⋃ E, groundBand (P D) (euclid (P D) (P E))) := by
  rintro u ⟨ha,hu⟩
  obtain ⟨x,y,hx,hy,hxy,hs,hs'⟩ := competing_centers (move_scene hr u) ha
  have hz : euclid u z ≤ 1 := hw hu
  have h₁ : euclid x z ≤ 5/2 := (euclid_tri _ u _).trans (by linarith)
  have h₂ : euclid y z ≤ 5/2 := (euclid_tri y x z).trans (by
    linarith [euclid_sym y x,euclid_tri x u z])
  rcases one_or_two hp (strict_transfer z hs) (strict_transfer z hs') h₁ h₂ hx hy with h|h
  · exact .inl (mem_iUnion.mpr h)
  · obtain ⟨D,E,_,hh⟩ := h
    exact .inr (mem_iUnion₂.mpr ⟨D,E,hh⟩)

theorem bands_volume {ι : Type} [Fintype ι] {P : ι → Point} {b : ι → ℝ}
    (hb : ∀ i, b i ∈ Icc 0 6) :
    volume (⋃ i, groundBand (P i) (b i)) ≤ ENNReal.ofReal (8*π*∑ i, b i) := by
  rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg
    (fun i _ => mul_nonneg (by positivity) (hb i).1)]
  exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum
    fun i _ => band_volume (P i) (hb i))

/-- Outer area is enough for the covering argument. This statement uses
no measurable choice of a peak in a randomly selected component. -/
theorem ground_area [Fintype ↥(holes z X)] (hr : RegularRain (arena z) plane X)
    (hh : Small h) (hp : Represents z X h P) (hw : W ⊆ roundDisk z 1) :
    volume ({u | test u true X} ∩ W) ≤
      ENNReal.ofReal (8*π*((∑ D : ↥(holes z X), holeDiam D.val) +
        ∑ D, ∑ E, euclid (P D) (P E))) := by
  have hm (D : ↥(holes z X)) : holeDiam D.val ∈ Icc 0 6 :=
    ⟨(hp.span hh D).1,(hp.span hh D).2.trans (by norm_num)⟩
  have hn (D) : 0 ≤ 8*π*∑ E, euclid (P D) (P E) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => euclid_nn _ _)
  have hs : 0 ≤ 8*π*∑ D : ↥(holes z X), holeDiam D.val :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (hm i).1)
  refine (measure_mono (ground_cover hr hp hw)).trans ((measure_union_le _ _).trans ?_)
  rw [mul_add,Finset.mul_sum (f := fun D => ∑ E, euclid (P D) (P E)),
    ENNReal.ofReal_add hs (Finset.sum_nonneg fun D _ => hn D),
    ENNReal.ofReal_sum_of_nonneg (fun D _ => hn D)]
  exact add_le_add (bands_volume hm) ((measure_iUnion_fintype_le _ _).trans
    (Finset.sum_le_sum fun D _ => bands_volume (P := fun _ => P D) (hp.sep D)))

theorem ground_integral (hr : RegularRain (arena z) plane X) (hh : Small h)
    (hl : lowField z X h) (hw : W ⊆ roundDisk z 1) (hW : MeasurableSet W) :
    letI := (holes_finite hr hh hl).fintype
    ∃ P : ↥(holes z X) → Point, Represents z X h P ∧ Function.Injective P ∧
      (∫⁻ u in W, {w | test w true X}.indicator 1 u) ≤
        ENNReal.ofReal (8*π*((∑ D : ↥(holes z X), holeDiam D.val) +
          ∑ D, ∑ E, euclid (P D) (P E))) := by
  let := (holes_finite hr hh hl).fintype
  obtain ⟨P,hp⟩ := representatives hr hh hl
  refine ⟨P,hp,hp.injective,(lintegral_indicator_one_le _).trans ?_⟩
  rw [Measure.restrict_apply' hW]
  exact ground_area hr hh hp hw

end RsaFormal.ForceFront.DiskDecision
