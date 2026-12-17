import SoftShelteringPoissonRain.Pocket.Conditional

/-! # Actual realization of both branches at the first post-prefix pocket proposal -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {z : Point} {t : ℝ}

/-- Almost surely on the crossing placement event, the decision time
is exactly the first subsequent pocket proposal. In particular this
statement concerns the same prehistory as the terminal event. -/
theorem decide_at_fill (z : Point) (ht : 0 < t) :
    ∀ᵐ ω ∂law plane, cut (earlier t) ω ∈ realized z true t →
      ∃ a p, Fits z a ∧ crosses z a ∧ First a (raw ω ∩ (earlier t)ᶜ) p ∧
        p ∈ winnersAt (arena z) (raw ω) ∧ decisionAt z ω = ENNReal.ofReal p.2 ∧
        (struck (arena z) (query z).C (raw ω) ↔ p.1 ∈ (query z).C) := by
  filter_upwards [decides z,regular (arena z) plane_meas,
    aligned (intensity plane),cleared (S := arena z) plane_meas (enclosing_query z).1
      ((enclosing_query z).2.mono subset_union_left) (query z).meas] with ω hd hr hal hc
  intro hh
  let X := raw (cut (earlier t) ω)
  let Y := raw (cut (earlier t)ᶜ ω)
  have he : X ∪ Y = raw ω := (raw_paste _ _).symm.trans (paste_separate _ _)
  have ho : Ordered t X Y := ⟨(raw_cut _ _).subset.trans inter_subset_right,
    (raw_cut _ _).subset.trans inter_subset_right⟩
  have hr' : RegularRain (arena z) plane (X ∪ Y) := he.symm ▸ hr
  have hrx := hr'.sub (Y := X) subset_union_left
  obtain ⟨a,ha,hh',hi,hw⟩ := actual_layout hh hrx ho.1
  have hcross : crosses z a := hh'
  have hn : ¬waiting a (seen (arena z) (raw ω)) := by
    intro h'
    have hs : seen (arena z) X ⊆ seen (arena z) (raw ω) := by
      have e : X = past t (raw ω) := raw_cut _ _
      rw [e]; exact before_sub hr _
    exact hc (undecided ha hcross (seen_legal hr) (hi.mono hs) h').1
  unfold waiting at hn
  push Not at hn
  obtain ⟨q,hq,hq'⟩ := hn
  obtain ⟨_,s,hs⟩ := (seen_mem hr).mp hq
  have ht' : t ≤ s := by
    by_contra! he'
    have hm : (q,s) ∈ winnersAt (arena z) X := by
      rw [ho.winners hr'.1,he]; exact ⟨hs,he'⟩
    exact hw q ((seen_mem hrx).mpr ⟨ha.hole_in hq',s,hm⟩) hq'
  let B := Y ∩ (hole a ×ˢ Icc t s)
  have hf : B.Finite := (hal.locally_finite ((hole_bounded a).prod isCompact_Icc.isBounded)).subset
    fun _ h => ⟨(raw_cut _ _).subset h.1 |>.1,h.2⟩
  have hb : (q,s) ∈ B := ⟨(raw_cut _ _).symm.subset ⟨hs.1,ht'.not_gt⟩,hq',ht',le_rfl⟩
  obtain ⟨p,hp,hmin⟩ := hf.toFinset.exists_min_image Prod.snd ⟨_,hf.mem_toFinset.mpr hb⟩
  have hp' := hf.mem_toFinset.mp hp
  have hfirst : First a Y p := by
    refine ⟨hp'.1,hp'.2.1,fun b hb hb' => ?_⟩
    rcases le_total b.2 s with h|h
    · exact hmin b (hf.mem_toFinset.mpr ⟨hb,hb',le_of_not_gt (ho.2 hb),h⟩)
    · exact hp'.2.2.2.trans h
  have hs' : persists z (query z).Aᶜ (X ∪ Y) := he.symm ▸ hd.1
  have htaken := first_taken ha hr' ho hi hw hfirst
  have htime := crossing_time ha hcross hr' ho hi hw ht.le hfirst hs'
  have heq := first_decides ha hr' ho hi hw hfirst
  rw [he] at htaken htime heq
  refine ⟨a,p,ha,hcross,by rwa [← raw_cut],htaken,htime,?_⟩
  have hno : ¬ struck (arena z) (query z).C (past t (raw ω)) := by
    have h' := no_old_hit ha (seen_legal hrx) hi hw
    exact fun h => h' (((query z).hit_seen hrx).mpr ((show X = past t (raw ω) from raw_cut _ _).symm ▸ h))
  rw [(query z).future_iff t hr.1,or_iff_right hno,heq]

end RsaFormal.ForceFront.Pocket
