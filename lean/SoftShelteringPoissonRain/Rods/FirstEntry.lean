import SoftShelteringPoissonRain.Rods.Window

/-! # Exact first-entry compensation, including windows wider than the exclusion distance -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {X : Sky} {p q : Atom} {a b t : ℝ}

def left (a x : ℝ) := min a (x-1)
def right (b x : ℝ) := max b (x+1)

def strip (a b : ℝ) : Set Pose := Icc 0 (2*π) ×ˢ (Ioo a b ×ˢ Ioo 0 1)

theorem strip_meas (a b) : MeasurableSet (strip a b) :=
  measurableSet_Icc.prod (measurableSet_Ioo.prod measurableSet_Ioo)

theorem strip_bounded (a b) : Bornology.IsBounded (strip a b) :=
  isCompact_Icc.isBounded.prod ((isCompact_Icc.isBounded.subset Ioo_subset_Icc_self).prod
    (isCompact_Icc.isBounded.subset Ioo_subset_Icc_self))

theorem strip_iff {u : Pose} : u ∈ strip a b ↔ u ∈ lane ∧ u.2.1 ∈ Ioo a b :=
  ⟨fun h => ⟨⟨h.1,trivial,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2.2⟩⟩

theorem strip_mass (a b) : poseMeasure (strip a b) = ENNReal.ofReal (b-a) := by
  rw [poseMeasure,strip,Measure.prod_prod,Disk.angle_mass,one_mul,Measure.volume_eq_prod,
    Measure.prod_prod,Real.volume_Ioo,Real.volume_Ioo]
  simp

theorem enlarged {x y : ℝ} (hx : x ∈ Ioo a b) :
    y ∉ Ioo (left a x) (right b x) ↔ y ∉ Ioo a b ∧ 1 ≤ |x-y| := by
  simp only [mem_Ioo,left,right,min_lt_iff,lt_max_iff,← not_lt (a := |x-y|),abs_lt]
  obtain ⟨_,_⟩ := hx
  grind

def physical (a b t : ℝ) (p : Atom) (X : Sky) :=
  p ∈ accepted X ∧ coord p ∈ Ioo a b ∧ p.2 < t ∧
    ∀ q ∈ accepted X, q.2 < p.2 → coord q ∉ Ioo a b

def first (a b t : ℝ) (p : Atom) (X : Sky) :=
  p ∈ strip a b ×ˢ Ioo 0 t ∧ silent (left a (coord p)) (right b (coord p)) p.2 X

theorem first_physical (h : Good X) (hp : p ∈ X) :
    first a b t p X ↔ physical a b t p X := by
  rw [first,silent_iff h]
  constructor
  · rintro ⟨⟨ha,_,ht⟩,hs⟩
    obtain ⟨hl,hx⟩ := strip_iff.mp ha
    refine ⟨⟨hp,(rule h hp hl).mpr ?_⟩,hx,ht,?_⟩
    · exact fun q hq hh => ((enlarged hx).mp (hs q hq hh)).2
    · exact fun q hq hh => ((enlarged hx).mp (hs q hq hh)).1
  · rintro ⟨hw,hx,ht,hs⟩
    exact ⟨⟨strip_iff.mpr ⟨hw.2.1,hx⟩,(h.2.2 hp).2,ht⟩,fun q hq hh =>
      (enlarged hx).mpr ⟨hs q hq hh,(rule h hp hw.2.1).mp hw.2 q hq hh⟩⟩

theorem first_unique (h : Good X) (hp : p ∈ X) (hq : q ∈ X)
    (hu : first a b t p X) (hv : first a b t q X) : p = q := by
  obtain ⟨h₁,h₂,_,h₃⟩ := (first_physical h hp).mp hu
  obtain ⟨h₄,h₅,_,h₆⟩ := (first_physical h hq).mp hv
  exact h.2.1 hp hq (le_antisymm (le_of_not_gt fun he => h₃ q h₄ he h₅)
    (le_of_not_gt fun he => h₆ p h₁ he h₂))

theorem first_exists (h : Good X) :
    (∃ p ∈ X, first a b t p X) ↔ ¬ silent a b t X := by
  rw [silent_iff h]
  constructor
  · rintro ⟨p,hp,he⟩ hn
    obtain ⟨hw,hx,ht,_⟩ := (first_physical h hp).mp he
    exact hn p hw ht hx
  · intro hn
    push Not at hn
    obtain ⟨p,hp,ht,hx⟩ := hn
    let A := {p ∈ accepted X | coord p ∈ Ioo a b}
    have hf : A.Finite := (local_finite h a b).subset fun _ h => ⟨h.1,Ioo_subset_Icc_self h.2⟩
    obtain ⟨q,hq,hm⟩ := hf.toFinset.exists_min_image Prod.snd
      ⟨p,hf.mem_toFinset.mpr ⟨hp,hx⟩⟩
    obtain ⟨hw,hq⟩ := hf.mem_toFinset.mp hq
    refine ⟨q,hw.1,(first_physical h hw.1).mpr ⟨hw,hq,
      (hm _ (hf.mem_toFinset.mpr ⟨hp,hx⟩)).trans_lt ht,?_⟩⟩
    exact fun r hr he hh => he.not_ge (hm r (hf.mem_toFinset.mpr ⟨hr,hh⟩))

theorem first_meas (a b t) : Measurable (fun z : Atom × Sample => first a b t z.1 (raw z.2)) := by
  have hx : Measurable (fun z : Atom × Sample => coord z.1) := coord_meas.comp measurable_fst
  exact (((strip_meas a b).prod measurableSet_Ioo).mem.comp measurable_fst).and
    (silent_meas (measurable_const.min (hx.sub_const _)) (measurable_const.max (hx.add_const _))
      measurable_fst.snd measurable_snd)

theorem first_insert (a b t : ℝ) (p : Atom) (X : Sky) :
    first a b t p (insert p X) ↔ first a b t p X := by
  have he : past p.2 (insert p X) = past p.2 X := by
    ext q
    simp only [past,mem_inter_iff,mem_insert_iff,Saturation.earlier,mem_ofPred_eq]
    grind
  rw [first,first,silent,silent,he]

theorem first_compensation (a b t : ℝ) :
    storm (emptyAt a b t)ᶜ = ∫⁻ p in strip a b ×ˢ Ioo 0 t,
      storm (emptyAt (left a (coord p)) (right b (coord p)) p.2) ∂base := by
  have he : (emptyAt a b t)ᶜ =ᵐ[storm] {ω | ∃ p ∈ raw ω, first a b t p (raw ω)} :=
    good.mono fun _ h => propext (first_exists h).symm
  rw [measure_congr he,one good_meas.mem good (first_meas a b t)
    (fun _ h _ hp _ hq => first_unique h hp hq),
    ← lintegral_indicator ((strip_meas _ _).prod measurableSet_Ioo)]
  apply lintegral_congr
  intro p
  by_cases h : p ∈ strip a b ×ˢ Ioo 0 t
  · rw [indicator_of_mem h]
    exact congrArg storm (Set.ext fun ω => (first_insert _ _ _ _ _).trans (and_iff_right h))
  · simp [first,h,indicator]

end RsaFormal.ForceFront.Rods
