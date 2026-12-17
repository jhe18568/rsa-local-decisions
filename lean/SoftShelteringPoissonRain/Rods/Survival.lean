import SoftShelteringPoissonRain.Rods.WaitVoid

/-! # Why an early guaranteed rod waits precisely for the next proposal in its own gap -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real


open Pocket (byTime arrivals)

variable {z t T l r y : ℝ} {X : Sky}

/-- A covering winner between the two old neighbors must lie in the closed
placement interval, including either exact contact with an old winner. -/
theorem Nearest.closed {Y : Sky} (hn : Nearest z X l r) (hs : (l,r) ∈ liveDomain)
    (hr : Good Y) (he : accepted X ⊆ accepted Y)
    {p : Atom} (hp : p ∈ accepted Y) (hc : coord p ∈ Ioo (z-1) z) :
    coord p ∈ Icc (z-l+1) (z+r-1) := by
  obtain ⟨a,ha,h₁⟩ := hn.left
  obtain ⟨b,hb,h₂⟩ := hn.right
  have hl : coord a < coord p := by linarith [hc.1,show 1 < l from hs.1]
  have hu : coord p < coord b := by linarith [hc.2,hn.right_pos]
  have h₃ := separated hr hp (he ha) (fun h => hl.ne (congrArg coord h.symm))
  have h₄ := separated hr (he hb) hp (fun h => hu.ne (congrArg coord h.symm))
  rw [abs_of_pos (sub_pos.mpr hl)] at h₃
  rw [abs_of_pos (sub_pos.mpr hu)] at h₄
  constructor <;> linarith

theorem Nearest.place (hn : Nearest z X l r) (hs : (l,r) ∈ sureDomain)
    (hy : y ∈ Ioo (z-l+1) (z+r-1)) : y ∈ Ioo (z-1) z ∧ slot X y := by
  obtain ⟨_,hl,hr⟩ := hs
  refine ⟨⟨by linarith [hy.1],by linarith [hy.2]⟩,?_⟩
  intro q hq
  rcases hn.outside q hq with he|he
  · linarith [hy.1,le_abs_self (y-coord q)]
  · linarith [hy.2,neg_le_abs (y-coord q)]

theorem still_lower (z : ℝ) (ht : 0 < t) (hT : t ≤ T) :
    still true z t T ≤ᵐ[storm] waitUntil z t T := by
  filter_upwards [good,nearest_ae z ht,waiting_distances z ht,old_choice z ht.le]
    with ω h hn he ho hv
  obtain ⟨hs,hv⟩ := (still_iff true z t T ω).mp hv
  have hw : ω ∈ waiting z t := he.mpr hs
  refine ⟨hw,?_⟩
  change ENNReal.ofReal T < tick (z-1) z ω
  apply lt_of_not_ge
  intro hf
  obtain ⟨p,hp,hc,hpT⟩ := (tick_le h (ht.le.trans hT)).mp hf
  have hu : t ≤ p.2 := by
    by_contra! hu
    have hp' : p ∈ accepted (past t (raw ω)) := by rw [accepted_past h]; exact ⟨hp,hu⟩
    exact hit_closed (hit_iff.mpr ⟨p,hp',hc⟩) (ho.mp hw).1
  have hh := hn.closed hs.1 h ((accepted_past h t).subset.trans inter_subset_left) hp hc
  exact hv p hp.1 (landing_iff.mpr ⟨hp.2.1,hh,hu,hpT⟩)

/-- This implication uses all rejected proposals too. As long as the
target is still uncovered, the old protected slots remain admissible. -/
theorem still_upper (z : ℝ) (ht : 0 < t) (hT : t ≤ T) :
    waitUntil z t T ≤ᵐ[storm] still false z t T := by
  filter_upwards [good,clean_ae z,nearest_ae z ht,waiting_distances z ht,old_choice z ht.le]
    with ω h hc hn he ho hw
  have hs : distances z t ω ∈ sureDomain := he.mp hw.1
  obtain ⟨ha,hd⟩ := ho.mp hw.1
  have hm : ¬ hit z (raw ω ∩ byTime T) := by
    have hv := (tick_gt h (ht.le.trans hT)).mp hw.2
    rw [arrivals,raw_cut] at hv
    exact not_not_intro hv
  have hr : Good (raw ω ∩ byTime T) := h.sub inter_subset_left
  have hu : accepted (past t (raw ω)) ⊆ accepted (raw ω ∩ byTime T) := by
    rw [accepted_past h,accepted_through h]
    exact fun p hp => ⟨hp.1,(show p.2 < t from hp.2).le.trans hT⟩
  apply (still_iff false z t T ω).mpr
  refine ⟨hs,?_⟩
  intro p hp hh
  obtain ⟨hl,hx,_,ht'⟩ := landing_iff.mp hh
  obtain ⟨hz,hx'⟩ := hn.place hs hx
  have hf := protected_sides hr (hc.sub inter_subset_left) hu ha hd hm hz hx'
  have hp' : p ∈ raw ω ∩ byTime T := ⟨hp,ht'⟩
  exact hm (hit_iff.mpr ⟨p,⟨hp',(rule hr hp' hl).mpr
    fun q hq _ => (hf q hq).le⟩,hz⟩)

theorem conditional_wait (z : ℝ) (ht : 0 < t) (hT : t ≤ T) :
    storm (waitUntil z t T) =
      ∫⁻ ω in distances z t ⁻¹' sureDomain, quietWeight t T (slack (distances z t ω)) ∂storm :=
  le_antisymm ((measure_mono_ae (still_upper z ht hT)).trans_eq (still_price false z ht hT))
    ((still_price true z ht hT).symm.le.trans (measure_mono_ae (still_lower z ht hT)))

end RsaFormal.ForceFront.Rods
