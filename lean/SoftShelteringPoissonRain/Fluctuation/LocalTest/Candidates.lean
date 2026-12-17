import SoftShelteringPoissonRain.Fluctuation.Windows.Corners

/-! # A Mecke union bound for candidates selected using the whole future -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Test

variable {P : Atom → Sky → Prop} {B : Set Pose} {u : ℝ}

def least (P : Atom → Sky → Prop) (p : Atom) (X : Sky) :=
  P p X ∧ ∀ q ∈ X, P q X → p.2 ≤ q.2

theorem least_meas (h : Measurable (fun z : Atom × Sample => P z.1 (raw z.2))) :
    Measurable (fun z : Atom × Sample => least P z.1 (raw z.2)) :=
  h.and (all_marks measurable_snd (P := fun (z : Atom × Sample) q => P q (raw z.2) → z.1.2 ≤ q.2)
    ((h.comp (measurable_snd.prodMk measurable_fst.snd)).imp
      (measurableSet_le measurable_fst.fst.snd measurable_snd.snd).mem))

theorem first_success (hb : Bornology.IsBounded B)
    (hd : ∀ q X, P q X → q ∈ B ×ˢ Ioi u) {ω} (ha : Aligned ω) :
    (∃ p ∈ raw ω, P p (raw ω)) ↔ ∃ p ∈ raw ω, least P p (raw ω) := by
  refine ⟨?_,fun ⟨p,hp,h⟩ => ⟨p,hp,h.1⟩⟩
  rintro ⟨p,hp,h⟩
  let E := {q ∈ raw ω | P q (raw ω) ∧ q.2 ≤ p.2}
  have hf : E.Finite := (ha.locally_finite (hb.prod
    (isCompact_Icc (a := u) (b := p.2)).isBounded)).subset
    fun _ h => ⟨h.1,(hd _ _ h.2.1).1,(hd _ _ h.2.1).2.le,h.2.2⟩
  obtain ⟨q,hq,hmin⟩ := hf.toFinset.exists_min_image Prod.snd
    ⟨p,hf.mem_toFinset.mpr ⟨hp,h,le_rfl⟩⟩
  obtain ⟨hq,hq',hle⟩ := hf.mem_toFinset.mp hq
  refine ⟨q,hq,hq',fun x hx h' => ?_⟩
  rcases le_total x.2 p.2 with he|he
  · exact hmin _ (hf.mem_toFinset.mpr ⟨hx,h',he⟩)
  · exact hle.trans he

/-- The selected candidate may depend on every subsequent mark. Only
after dropping minimality on the Mecke side do we split time. -/
theorem candidates (hb : Bornology.IsBounded B)
    (hd : ∀ q X, P q X → q ∈ B ×ˢ Ioi u)
    (hm : Measurable (fun z : Atom × Sample => P z.1 (raw z.2))) :
    storm {ω | ∃ q ∈ raw ω, P q (raw ω)} ≤
      ∫⁻ p, storm {ω | P p (insert p (raw ω))} ∂base := by
  have he : storm {ω | ∃ q ∈ raw ω, P q (raw ω)} =
      storm {ω | ∃ q ∈ raw ω, least P q (raw ω)} :=
    measure_congr ((aligned base).mono fun _ h => propext (first_success hb hd h))
  rw [he,one (P := least P) (G := Distinct) distinct_meas.mem (distinct univ) (least_meas hm)
    (fun _ h p hp q hq h₁ h₂ => h hp hq (le_antisymm (h₁.2 q hq h₂.1) (h₂.2 p hp h₁.1)))]
  exact lintegral_mono fun _ => measure_mono fun _ h => h.1

end Test

end RsaFormal.ForceFront.Fluctuation
