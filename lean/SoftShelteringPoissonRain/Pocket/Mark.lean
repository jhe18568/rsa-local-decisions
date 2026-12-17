import SoftShelteringPoissonRain.Pocket.Filling

/-! # The first filling center is uniform on the actual available pocket -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {A : Set Pose} {a : Box} {t : ℝ}

def firstMark (a : Box) (A : Set Pose) (Y : Sky) :=
  ∃ p ∈ Y, p.1 ∈ A ∧ First a Y p

def preempt (a : Box) (A : Set Pose) (p : Atom) (Y : Sky) :=
  p.1 ∈ A ∧ ∀ q ∈ Y, q.1 ∈ hole a → p.2 ≤ q.2

theorem preempt_meas (a : Box) (hm : MeasurableSet A) :
    Measurable (fun z : Atom × Sample => preempt a A z.1 (raw z.2)) :=
  (hm.mem.comp measurable_fst.fst).and
    (all_marks measurable_snd (P := fun (z : Atom × Sample) q => q.1 ∈ hole a → z.1.2 ≤ q.2)
      (((hole_meas a).mem.comp measurable_snd.fst).imp
        (measurableSet_le measurable_fst.fst.snd measurable_snd.snd).mem))

theorem mark_iff (hs : A ⊆ hole a) (Y : Sky) :
    firstMark a A Y ↔ ∃ p ∈ Y, preempt a A p Y :=
  ⟨fun ⟨p,hp,h,h'⟩ => ⟨p,hp,h,h'.2.2⟩,fun ⟨p,hp,h,he⟩ => ⟨p,hp,h,hp,hs h,he⟩⟩

theorem firstMark_meas (hm : MeasurableSet A) (hs : A ⊆ hole a) :
    Measurable (fun ω => firstMark a A (raw ω)) := by
  simp only [mark_iff hs]
  exact search measurable_id (P := fun ω p => preempt a A p (raw ω))
    ((preempt_meas _ hm).comp measurable_swap)

theorem first_density (a : Box) (p : Atom) (hp : 0 < p.2) :
    storm {ω | preempt a A p (insert p (raw ω))} =
      (space A).indicator (fun p => noArrival (size a) p.2) p := by
  by_cases he : p.1 ∈ A
  · have h : {ω | preempt a A p (insert p (raw ω))} =
        {ω | ∀ q ∈ raw ω, q ∉ space (hole a) ∩ earlier p.2} := by
      ext ω
      apply Iff.intro
      · exact fun h _ hq he' => (h.2 _ (.inr hq) he'.1).not_gt he'.2
      · intro h
        refine ⟨he,?_⟩
        rintro q (rfl|hq) hh
        · exact le_rfl
        · exact le_of_not_gt fun h' => h _ hq ⟨hh,h'⟩
    have hm : MeasurableSet (space (hole a) ∩ earlier p.2) :=
      ((hole_meas a).preimage measurable_fst).inter (earlier_meas _)
    rw [h,no_rain hm,slab_volume,
      decay_finite (ENNReal.mul_ne_top (hole_bounded _).measure_lt_top.ne ENNReal.ofReal_ne_top),
      ENNReal.toReal_mul,ENNReal.toReal_ofReal hp.le,
      indicator_of_mem (show p ∈ space A from he)]
    rfl
  · simp [preempt,he,space,indicator]

theorem marked_mass (h : Valid a) (hm : MeasurableSet A) (hs : A ⊆ hole a) :
    storm {ω | firstMark a A (raw ω)} =
      poseMeasure A * ENNReal.ofReal (1/size a) := by
  have hu : ∀ X, Distinct X → ∀ p ∈ X, ∀ q ∈ X,
      preempt a A p X → preempt a A q X → p = q :=
    fun _ h p hp q hq h₁ h₂ => h hp hq (le_antisymm
      (h₁.2 q hq (hs h₂.1)) (h₂.2 p hp (hs h₁.1)))
  simp only [mark_iff hs]
  rw [one (G := Distinct) distinct_meas.mem (distinct univ) (preempt_meas a hm) hu]
  have he : ∀ᵐ p ∂base, storm {ω | preempt a A p (insert p (raw ω))} =
      (space A).indicator (fun p => noArrival (size a) p.2) p :=
    (ae_restrict_mem (μ := ambient) (MeasurableSet.univ.prod
      (measurableSet_Ioi (a := (0:ℝ))))).mono fun p hp => first_density a p hp.2
  have he' : base.restrict (space A) = (poseMeasure.restrict A).prod times := by
    rw [split_base,show space A = A ×ˢ univ by ext; simp [space],← Measure.prod_restrict,
      Measure.restrict_univ]
  rw [lintegral_congr_ae he,lintegral_indicator (s := space A) (hm.preimage measurable_fst),
    he',lintegral_prod (fun p : Atom => noArrival (size a) p.2)
      ((noArrival_meas _).comp measurable_snd).aemeasurable]
  dsimp only
  rw [exponential h.pos,setLIntegral_const,mul_comm]

theorem uniform (h : Valid a) (hm : MeasurableSet A) (hs : A ⊆ hole a) (ht : 0 ≤ t) :
    (fresh plane t).real {ω | firstMark a A (raw ω)} = poseMeasure.real A / size a := by
  have he (X : Sky) : firstMark a A (delay t '' X) ↔ firstMark a A X := by
    rw [mark_iff hs,mark_iff hs]
    constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,hp',hh⟩
      exact ⟨p,hp,hp',fun q hq hc =>
        le_of_add_le_add_right (show p.2+t ≤ q.2+t from hh _ ⟨q,hq,rfl⟩ hc)⟩
    · rintro ⟨p,hp,hp',hh⟩
      refine ⟨_,⟨p,hp,rfl⟩,hp',?_⟩
      rintro _ ⟨q,hq,rfl⟩ hq'
      exact add_le_add_left (hh _ hq hq') t
  have h' := transport (P := firstMark a A) (delay_preserves plane_meas ht)
    (firstMark_meas hm hs)
  simp only [he] at h'
  rw [measureReal_def,← h',show spray (intensity plane) = storm from plane_law,marked_mass h hm hs,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (one_div_nonneg.mpr h.pos.le),measureReal_def]
  ring

end RsaFormal.ForceFront.Pocket
