import SoftShelteringPoissonRain.Positive.SupportRadius
import SoftShelteringPoissonRain.Saturation.Spatial

/-! # Back on the actual prefix, at a fixed time independent of the degree -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Panel

variable (P : Panel) (n : ℕ) {t : ℝ}

def observer : Scene :=
  {P.S with
    F := P.region n
    bounded := around_bounded P.ok.turns _ _
    borel := P.ok.domain.inter (around_meas _ _)}

theorem seen_local {X : Sky} (hx : RegularRain P.S P.Ω X) :
    let Y := positions P.S X
    let U := seen (P.observer n) X
    Y ⊆ P.Ω ∧ (↑U : Set Pose) ⊆ P.Ω ∧ (∀ p ∈ P.region n, p ∈ Y ↔ p ∈ U) := by
  have he : held (P.observer n) X = P.region n ∩ positions P.S X := by
    unfold held positions
    rw [winners_eq (S := P.observer n) (U := P.S) rfl]
    ext p
    exact ⟨fun ⟨hp,t,h⟩ => ⟨hp,_,h,rfl⟩,by rintro ⟨hp,⟨_,s⟩,h,rfl⟩; exact ⟨hp,s,h⟩⟩
  have hf : (held (P.observer n) X).Finite := by
    rw [he]
    let Q : Task := ⟨P.Ω,P.region n,∅,True,∅,fun _ => ∅⟩
    have hb : (Q.localList P.S X).Finite :=
      Task.finite_list (P.observer n).borel (P.observer n).bounded hx.1 hx.2.1
    have hs : X ∩ space P.Ω = X := inter_eq_self_of_subset_left fun _ h => (hx.2.2 h).1
    refine (hb.image Prod.fst).subset ?_
    rintro _ ⟨hp,q,hq,rfl⟩
    exact ⟨q,⟨by simpa only [Q,Task.kept,hs] using hq,hp⟩,rfl⟩
  have hw (p) : p ∈ seen (P.observer n) X ↔ p ∈ P.region n ∩ positions P.S X := by
    rw [seen_mem_finite hf,he]
  refine ⟨?_,fun p hp => ((hw p).mp hp).1.1,fun p hp => ?_⟩
  · rintro _ ⟨q,hq,rfl⟩
    exact (hx.2.2 hq.1).1
  · exact ((hw p).trans (and_iff_right hp)).symm

theorem observed {X : Sky} (hx : RegularRain P.S P.Ω X) :
    let Y := positions P.S X
    let U : Set Pose := seen (P.observer n) X
    P.credit Y = P.credit U ∧ P.earn n Y = P.earn n U ∧ P.lose n Y = P.lose n U ∧
    P.unresolved n Y = P.unresolved n U ∧ P.topHit n Y = P.topHit n U ∧ P.other n Y = P.other n U :=
  let h := P.seen_local n hx
  P.same n h.1 h.2.1 h.2.2

def unpaid (t : ℝ) (n : ℕ) :=
  now (P.observer n) P.Ω t (observe (P.unresolved n))

theorem unpaid_limit (t : ℝ) : Tendsto (P.unpaid t) atTop (nhds 0) := by
  have h := old_regular P.S P.ok.domain t
  have hz : (0:ℝ) = ∫ _ : Sample, (0:ℝ) ∂old P.Ω t := by simp
  conv => rhs; rw [hz]
  unfold unpaid now expect
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun k => (read_int _ _ (P.unit_unresolved k)).aestronglyMeasurable
  · refine Eventually.of_forall fun k => Eventually.of_forall fun ω => ?_
    have hi := (P.unit_unresolved k).2 (seen (P.observer k) (raw ω))
    exact (Real.norm_of_nonneg hi.1).trans_le hi.2
  · filter_upwards [h] with ω hw
    exact (P.shrinks _).congr' (Eventually.of_forall fun k => (P.observed k hw).2.2.2.1)

theorem credited (ht : 0 < t) :
    now (P.observer n) P.Ω t (observe P.credit) = hitProb P.S P.Ω P.C (ENNReal.ofReal t) := by
  rw [current_eq _ P.ok.domain P.ok.target ht,← integral_indicator_one (struck_meas P.S P.ok.target)]
  apply integral_congr_ae
  filter_upwards [old_regular P.S P.ok.domain t] with x hx
  rw [observe,← (P.observed n hx).1,credit,I,reached_iff]
  rfl

theorem actual (ht : 0 < t) :
    let value := now (P.observer n) P.Ω t
    let terminal := hitProb P.S P.Ω P.C ⊤
    value (observe (P.topHit n)) ≤ terminal ∧ value (observe (P.lose n)) ≤ 1 - terminal ∧
    value (observe (P.earn n)) ≤ terminal - hitProb P.S P.Ω P.C (ENNReal.ofReal t) ∧
    value (observe (P.other n)) ≤ 1 - (terminal - hitProb P.S P.Ω P.C (ENNReal.ofReal t)) := by
  let V := now (P.observer n) P.Ω t
  let a := hitProb P.S P.Ω P.C ⊤
  have ha : V (observe (P.topHit n)) ≤ a := by
    rw [show a = _ from terminal_eq P.S P.ok.domain P.ok.target ht.le]
    refine integral_mono_ae (read_int _ _ (P.unit_top n))
      (conditional_int P.S P.ok.domain P.ok.target t) ?_
    filter_upwards [old_regular P.S P.ok.domain t] with x hx
    exact (P.observed n hx).2.2.2.2.1.symm.trans_le (P.ok_score n _).1
  have hb : V (observe (P.lose n)) ≤ 1 - a := by
    rw [show a = _ from terminal_eq P.S P.ok.domain P.ok.target ht.le,
      show (1:ℝ) = ∫ _ : Sample, (1:ℝ) ∂old P.Ω t by simp,
      ← integral_sub (integrable_const _) (conditional_int _ P.ok.domain P.ok.target t)]
    refine integral_mono_ae (read_int _ _ (P.unit_lose n))
      ((integrable_const _).sub (conditional_int _ P.ok.domain P.ok.target t)) ?_
    filter_upwards [old_regular P.S P.ok.domain t] with x hx
    exact (P.observed n hx).2.2.1.symm.trans_le (P.ok_score n _).2.1
  have hi : V (observe P.credit) = hitProb P.S P.Ω P.C (ENNReal.ofReal t) := P.credited n ht
  have he : V (observe (P.topHit n)) = V (observe P.credit) + V (observe (P.earn n)) :=
    integral_add (read_int _ _ P.unit_credit) (read_int _ _ (P.unit_earn n))
  have hf : V (observe (P.other n)) = V (observe P.credit) + V (observe (P.lose n)) :=
    integral_add (read_int _ _ P.unit_credit) (read_int _ _ (P.unit_lose n))
  refine ⟨ha,hb,?_,?_⟩
  · exact (le_sub_iff_add_le'.mpr (hi ▸ he.symm.trans_le ha))
  · rw [← hi,show now (P.observer n) P.Ω t (observe (P.other n)) = _ from hf]
    exact (add_le_add le_rfl hb).trans_eq (by unfold a; ring)

end Panel

end RsaFormal.ForceFront.Positive
