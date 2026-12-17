import SoftShelteringPoissonRain.Rods.HalfSplit

/-! # Independent halves of the rod window and reflection of the left-endpoint process -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real


variable {X : Sky} {p : Atom} {t b : ℝ}

def halfSilent (left : Bool) (b t : ℝ) (X : Sky) :=
  if left then silent (-1) 0 t (X ∩ leftSide)
  else silent 0 b t (X ∩ leftSideᶜ)

def half (b t : ℝ) := storm.real {ω | halfSilent false b t (raw ω)}

theorem half_meas (i b t) : Measurable (fun ω => halfSilent i b t (raw ω)) := by
  cases i
  · simpa only [raw_cut,halfSilent,Bool.false_eq_true,ite_false,ite_true] using
      (silent_meas (a := fun _ => 0) (b := fun _ => b) (t := fun _ => t)
        measurable_const measurable_const measurable_const (cut_meas leftSide_meas.compl))
  · simpa only [raw_cut,halfSilent,Bool.false_eq_true,ite_false,ite_true] using
      (silent_meas (a := fun _ => -1) (b := fun _ => 0) (t := fun _ => t)
        measurable_const measurable_const measurable_const (cut_meas leftSide_meas))

theorem half_parts (hb : 1 ≤ b) (t) :
    Q (-1) b t = storm.real {ω | halfSilent true 1 t (raw ω)} * half b t := by
  have he : emptyAt (-1) b t =ᵐ[storm]
      {ω | halfSilent true 1 t (raw ω) ∧ halfSilent false b t (raw ω)} := by
    filter_upwards [good,clean_ae 0] with ω h hc
    change silent (-1) b t (raw ω) = (silent (-1) 0 t (raw ω ∩ leftSide) ∧
      silent 0 b t (raw ω ∩ leftSideᶜ))
    rw [silent,silent,silent,show past t (raw ω ∩ leftSide) = past t (raw ω) ∩ leftSide
      by unfold past; exact inter_right_comm ..,
      show past t (raw ω ∩ leftSideᶜ) = past t (raw ω) ∩ leftSideᶜ
      by unfold past; exact inter_right_comm ..]
    exact propext (half_void (h.sub inter_subset_left) (hc.sub inter_subset_left) hb)
  have hl : ReadsPart leftSide (halfSilent true 1 t) := by
    intro X; simp [halfSilent,inter_assoc]
  have hr : ReadsPart leftSideᶜ (halfSilent false b t) := by
    intro X; simp [halfSilent,inter_assoc]
  rw [Q,measureReal_def,measure_congr he,parts leftSide_meas (half_meas _ _ _)
    (half_meas _ _ _) hl hr,ENNReal.toReal_mul]
  rfl

def mirror (p : Atom) : Atom := ((p.1.1,(-p.1.2.1,p.1.2.2)),p.2)

theorem mirror_law : MeasurePreserving mirror base base := by
  have h : MeasurePreserving (fun x : Point => (-x.1,x.2)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg _).prod (MeasurePreserving.id _)
  have hh : MeasurePreserving mirror ambient ambient :=
    ((MeasurePreserving.id _).prod h).prod (MeasurePreserving.id _)
  have he : mirror ⁻¹' (univ ×ˢ Ioi (0:ℝ)) = univ ×ˢ Ioi (0:ℝ) := by ext; simp [mirror]
  have hm := hh.restrict_preimage (MeasurableSet.univ.prod (measurableSet_Ioi (a := (0:ℝ))))
  rw [he] at hm
  exact hm

theorem mirror_good : ∀ᵐ ω ∂storm, Good (mirror '' raw ω) := by
  rw [ae_iff]
  exact (Positive.transport (P := fun X => ¬ Good X) mirror_law good_meas.mem.not).trans
    (ae_iff.mp good)

theorem mirror_coord (p) : coord (mirror p) = -coord p := rfl

theorem mirror_lane (p) : (mirror p).1 ∈ lane ↔ p.1 ∈ lane := by simp [lane,mirror]

theorem rigid_table {g : Atom → Atom} (h : Good X) (hr : Good (g '' X))
    (ht : ∀ p, (g p).2 = p.2) (hl : ∀ p, (g p).1 ∈ lane ↔ p.1 ∈ lane)
    (he : ∀ p q, |coord (g p)-coord (g q)| = |coord p-coord q|) :
    g '' accepted X = accepted (g '' X) := by
  refine unique_table hr ?_ ?_
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨mem_image_of_mem _ hp.1,(hl _).mpr hp.2.1⟩
  · rintro _ ⟨p,hp,rfl⟩ hd
    have hmem : g p ∈ g '' accepted X ↔ p ∈ accepted X := by
      refine ⟨?_,mem_image_of_mem _⟩
      rintro ⟨q,hq,he'⟩
      have hi := h.2.1 hq.1 hp ((ht _).symm.trans ((congrArg Prod.snd he').trans (ht _)))
      rwa [← hi]
    rw [hmem]
    change (p ∈ X ∧ won X p) ↔ _
    rw [and_iff_right hp,rule h hp ((hl _).mp hd)]
    constructor
    · rintro hx _ ⟨q,hq,rfl⟩ hu
      rw [ht,ht] at hu
      rw [he]
      exact hx _ hq hu
    · intro hx q hq hu
      rw [← he]
      exact hx _ (mem_image_of_mem _ hq) (by rwa [ht,ht])

theorem mirror_table (h : Good X) (hr : Good (mirror '' X)) :
    mirror '' accepted X = accepted (mirror '' X) :=
  rigid_table h hr (fun _ => rfl) mirror_lane
    (fun _ _ => by rw [mirror_coord,mirror_coord,neg_sub_neg,abs_sub_comm])

theorem mirror_side (h : Good X) (hr : Good (mirror '' X)) (hc : clean 0 X) (t) :
    halfSilent true 1 t (mirror '' X) ↔ halfSilent false 1 t X := by
  have he : mirror '' X ∩ leftSide = mirror '' (X ∩ leftSideᶜ) := by
    rw [← image_inter_preimage]
    apply congrArg (image mirror)
    ext p
    by_cases hp : p ∈ X
    · have hu := (hc p hp).2.2.1
      simp only [leftSide,mem_inter_iff,mem_preimage,mem_ofPred_eq,mirror_coord,mem_compl_iff]
      grind
    · simp [hp]
  change silent (-1) 0 t (mirror '' X ∩ leftSide) ↔ silent 0 1 t (X ∩ leftSideᶜ)
  rw [silent_iff (hr.sub inter_subset_left),silent_iff (h.sub inter_subset_left),he,
    ← mirror_table (h.sub inter_subset_left) (hr.sub (image_mono inter_subset_left))]
  simp only [forall_mem_image,mirror_coord]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro _
  apply forall_congr'
  intro _
  simp [mem_Ioo]
  grind

theorem half_factor (hb : 1 ≤ b) (t) :
    Q (-1) b t = half 1 t * half b t := by
  rw [half_parts hb]
  congr 1
  apply congrArg ENNReal.toReal
  refine (Positive.transport (P := halfSilent true 1 t) mirror_law
    (half_meas _ _ _)).symm.trans ?_
  apply measure_congr
  filter_upwards [good,mirror_good,clean_ae 0] with ω h hr hc
  exact propext (mirror_side h hr hc t)

end RsaFormal.ForceFront.Rods
