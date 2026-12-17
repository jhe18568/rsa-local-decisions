import SoftShelteringPoissonRain.Pocket.Rain

/-! # Poisson density in the prescribed order, without a permutation multiplier -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {z : Point} {A : Set Box} {X : Sky} {t : ℝ} {x : RowT 6}

def contained (A : Set Box) (z : Point) := ∀ a ∈ A, ∀ i, euclid (a i) z < 3

theorem row_inside (hc : contained A z) (h : inOrder A t x) :
    range x ⊆ cylinder z t :=
  range_subset_iff.mpr fun i => ⟨⟨h.2.1 i,hc _ h.1 i⟩,h.2.2.1 i⟩

theorem exact_row (hc : contained A z) (hs : range x ⊆ X) (h : before A z t x X) :
    X ∩ cylinder z t = range x :=
  Subset.antisymm h.2 (subset_inter hs (row_inside hc h.1))

theorem ordered_unique (hc : contained A z) (hd : Distinct X)
    (x y) (hx : range x ⊆ X) (hy : range y ⊆ X)
    (h : before A z t x X) (h' : before A z t y X) : x = y :=
  same_order h.1.2.2.2 h'.1.2.2.2 ((exact_row hc hx h).symm.trans (exact_row hc hy h'))
    (hd.mono hx)

theorem no_label (x : RowT 6) : ∀ᵐ ω ∂storm, Disjoint (raw ω) (range x) := by
  have hm : MeasurableSet (range x) := (finite_range x).measurableSet
  have he : base (range x) = 0 := by
    refine measure_mono_null (t := ⋃ i, Prod.snd ⁻¹' {(x i).2}) ?_ (measure_iUnion_null fun i =>
      le_bot_iff.mp ((Measure.restrict_le_self _).trans_eq (atomless_time _)))
    rintro _ ⟨i,rfl⟩; exact mem_iUnion.mpr ⟨i,rfl⟩
  filter_upwards [supported (μ := base) hm.compl (measure_eq_zero_iff_ae_notMem.mp he)] with ω hw
  exact Set.disjoint_left.mpr fun _ hp => hw hp

def density (t : ℝ) := ENNReal.ofReal (exp (-(9*π*t))) * (ENNReal.ofReal t^6 / 720)

theorem density_pos (ht : 0 < t) : 0 < density t := by
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
    (ENNReal.div_pos (pow_ne_zero _ (ENNReal.ofReal_pos.mpr ht).ne') (by finiteness)).ne'

theorem no_extra (x : RowT 6) (z : Point) (ht : 0 < t) :
    storm {ω | before A z t x (range x ∪ raw ω)} =
      {x | inOrder A t x}.indicator (fun _ => ENNReal.ofReal (exp (-(9*π*t)))) x := by
  by_cases hx : inOrder A t x
  · have he : {ω | before A z t x (range x ∪ raw ω)} =ᵐ[storm]
        {ω | ∀ p ∈ raw ω, p ∉ cylinder z t} := by
      filter_upwards [no_label x] with ω hw
      apply propext
      exact ⟨fun h p hp hm => Set.disjoint_left.mp hw hp (h.2 ⟨.inr hp,hm⟩),
        fun h => ⟨hx,fun _ hp => hp.1.resolve_right fun h' => h _ h' hp.2⟩⟩
    rw [measure_congr he,no_rain (cylinder_meas _ _),cylinder_volume _ ht,
      decay_finite ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (by positivity),
      indicator_of_mem (show x ∈ {x | inOrder A t x} from hx)]
  · simp [before,hx,indicator]

theorem cylinder_law (ha : MeasurableSet A) (hc : contained A z) (ht : 0 < t) :
    storm {ω | sixOnly A z t (raw ω)} = density t * volume A := by
  have h := tuples (G := Distinct) (P := before A z t) distinct_meas.mem (distinct univ)
    (before_meas ha z t) (fun x _ hx => fun _ _ h => hx.1.2.2.2.injective (congrArg Prod.snd h))
    (fun _ hd => ordered_unique hc hd)
  simp_rw [fun x => no_extra (A := A) x z ht] at h
  rw [lintegral_indicator (inOrder_meas ha t),setLIntegral_const,order_mass ha] at h
  exact h.trans (by unfold density; ac_rfl)

theorem prefix_law (ha : MeasurableSet A) (hc : contained A z) (ht : 0 < t) :
    old plane t {ω | sixOnly A z t (raw ω)} = density t * volume A := by
  have hm : MeasurableSet {ω | sixOnly A z t (raw ω)} :=
    (exists_row (before_meas ha _ _)).setOf
  have he : cut (earlier t) ⁻¹' {ω | sixOnly A z t (raw ω)} =
      {ω | sixOnly A z t (raw ω)} := by
    ext ω
    simp only [mem_preimage,mem_ofPred_eq,raw_cut]
    have hs : cylinder z t ⊆ earlier t := fun _ hp => hp.2.2
    constructor
    · rintro ⟨x,hx,h₁,h₂⟩
      exact ⟨x,hx.trans inter_subset_left,h₁,fun _ hp => h₂ ⟨⟨hp.1,hs hp.2⟩,hp.2⟩⟩
    · rintro ⟨x,hx,h₁,h₂⟩
      exact ⟨x,subset_inter hx ((row_inside hc h₁).trans hs),h₁,fun _ hp => h₂ ⟨hp.1.1,hp.2⟩⟩
  rw [← (cut_law_raw (intensity plane) (earlier_meas t)).measure_preimage hm.nullMeasurableSet,
    he,show spray (intensity plane) = storm from plane_law,cylinder_law ha hc ht]

end RsaFormal.ForceFront.Pocket
