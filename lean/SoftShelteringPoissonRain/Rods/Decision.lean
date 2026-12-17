import SoftShelteringPoissonRain.Rods.Conditional

/-! # The first decision is the later of two first accepted-window clocks -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

open Pocket (byTime arrivals)
variable {a b t z : ℝ} {X : Sky}

def tick (a b : ℝ) (ω : Sample) :=
   ⨅ p : {p ∈ accepted (raw ω) | coord p ∈ Ioo a b}, ENNReal.ofReal p.val.2

def decisionAt (z : ℝ) (ω : Sample) := max (tick (z-2) z ω) (tick (z-1) (z+1) ω)

theorem tick_lt (a b : ℝ) (ω : Sample) (t : ℝ≥0∞) :
    tick a b ω < t ↔ ∃ p ∈ accepted (raw ω), coord p ∈ Ioo a b ∧ ENNReal.ofReal p.2 < t := by
  rw [tick,iInf_lt_iff]
  exact ⟨fun ⟨p,h⟩ => ⟨_,p.2.1,p.2.2,h⟩,fun ⟨p,hp,hx,he⟩ => ⟨⟨p,hp,hx⟩,he⟩⟩

theorem tick_meas (a b) : Measurable (tick a b) := by
  apply measurable_of_Iio
  intro t
  have he : tick a b ⁻¹' Iio t =
      {ω | ∃ p ∈ raw ω, won (raw ω) p ∧ coord p ∈ Ioo a b ∧ ENNReal.ofReal p.2 < t} := by
    ext ω
    rw [mem_preimage,mem_Iio,tick_lt]
    exact exists_congr fun _ => and_assoc
  rw [he]
  exact (search measurable_id (P := fun ω p => won (raw ω) p ∧
    coord p ∈ Ioo a b ∧ ENNReal.ofReal p.2 < t) (won_meas.and
      ((measurableSet_Ioo.mem.comp (coord_meas.comp measurable_snd)).and
        (measurableSet_lt measurable_snd.snd.ennreal_ofReal measurable_const).mem))).setOf

theorem decision_meas (z) : Measurable (decisionAt z) :=
  (tick_meas _ _).max (tick_meas _ _)

theorem accepted_through (h : Good X) (t) :
    accepted (X ∩ byTime t) = accepted X ∩ byTime t := by
  have he : line (X ∩ byTime t) = line X ∩ byTime t := by
    ext p
    exact ⟨by rintro ⟨q,⟨⟨hq,ht⟩,hd⟩,rfl⟩; exact ⟨⟨q,⟨hq,hd⟩,rfl⟩,ht⟩,
      by rintro ⟨⟨q,⟨hq,hd⟩,rfl⟩,ht⟩; exact ⟨q,⟨⟨hq,ht⟩,hd⟩,rfl⟩⟩
  have hw (p) (hp : p ∈ X) (hd : p.1 ∈ lane) (ht : p ∈ byTime t) :
      chosen model (line (X ∩ byTime t)) (pin p) ↔ chosen model (line X) (pin p) := by
    have hh := Pocket.winners_inclusive (causal_line h) t
    rw [← he] at hh
    exact ⟨fun h => (show pin p ∈ winnersAt model (line X) ∩ byTime t from
      hh.subset ⟨⟨p,⟨⟨hp,ht⟩,hd⟩,rfl⟩,h⟩).1.2,fun h =>
        (hh.symm.subset (show pin p ∈ _ from ⟨⟨⟨p,⟨hp,hd⟩,rfl⟩,h⟩,ht⟩)).2⟩
  ext p
  exact ⟨fun ⟨⟨hp,ht⟩,hd,h⟩ => ⟨⟨hp,hd,(hw _ hp hd ht).mp h⟩,ht⟩,
    fun ⟨⟨hp,hd,h⟩,ht⟩ => ⟨⟨hp,ht⟩,hd,(hw _ hp hd ht).mpr h⟩⟩

theorem tick_le {ω : Sample} (h : Good (raw ω)) (ht : 0 ≤ t) :
    tick a b ω ≤ ENNReal.ofReal t ↔ ∃ p ∈ accepted (raw ω), coord p ∈ Ioo a b ∧ p.2 ≤ t := by
  let A := {p ∈ accepted (raw ω) | coord p ∈ Ioo a b}
  constructor
  · intro he
    obtain ⟨p,hp,hx,_⟩ := (tick_lt a b ω ⊤).mp (he.trans_lt ENNReal.ofReal_lt_top)
    have hf : A.Finite := (local_finite h a b).subset fun _ h => ⟨h.1,Ioo_subset_Icc_self h.2⟩
    obtain ⟨q,hq,hmin⟩ := hf.toFinset.exists_min_image Prod.snd
      ⟨p,hf.mem_toFinset.mpr ⟨hp,hx⟩⟩
    obtain ⟨hh,hh'⟩ := hf.mem_toFinset.mp hq
    refine ⟨q,hh,hh',(ENNReal.ofReal_le_ofReal_iff ht).mp (le_trans ?_ he)⟩
    exact le_iInf fun r => ENNReal.ofReal_le_ofReal (hmin _ (hf.mem_toFinset.mpr r.property))
  · rintro ⟨p,hp,hx,he⟩
    exact iInf_le_of_le (⟨p,hp,hx⟩ : A) (ENNReal.ofReal_le_ofReal he)

theorem tick_gt {ω : Sample} (h : Good (raw ω)) (ht : 0 ≤ t) :
    ENNReal.ofReal t < tick a b ω ↔ voidIn a b (raw (arrivals t ω)) := by
  rw [← not_le,tick_le h ht,arrivals,raw_cut,voidIn,accepted_through h]
  exact ⟨fun hn p hp hx => hn ⟨p,hp.1,hx,hp.2⟩,fun hn ⟨p,hp,hx,ht⟩ =>
    hn _ ⟨hp,ht⟩ hx⟩

theorem decision_rule (z : ℝ) :
    ∀ᵐ ω ∂storm, ∀ t : ℝ, 0 ≤ t →
      (ENNReal.ofReal t < decisionAt z ω ↔ undecided z (raw (arrivals t ω))) ∧
      (decisionAt z ω ≤ ENNReal.ofReal t ↔
        (lower z (raw (arrivals t ω)) ↔ upper z (raw (arrivals t ω)))) := by
  filter_upwards [good,clean_ae z] with ω h hc
  intro t ht
  have hh : ENNReal.ofReal t < decisionAt z ω ↔ undecided z (raw (arrivals t ω)) := by
    rw [decisionAt,lt_max_iff,tick_gt h ht,tick_gt h ht,undecided]
  have hs : raw (arrivals t ω) ⊆ raw ω := (raw_cut _ _).subset.trans inter_subset_left
  exact ⟨hh,by rw [meet (h.sub hs) (hc.sub hs),← hh,not_lt]⟩

end RsaFormal.ForceFront.Rods
