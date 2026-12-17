import SoftShelteringPoissonRain.DiskDecision.LastClearance
import SoftShelteringPoissonRain.DiskDecision.LateMoment

/-! # The late-winner estimate directly through the exponentially weighted annuli -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {δ : ℝ}

theorem all_label_moment (k : ℕ) [NeZero k] :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ z (R : Rule k), R.Borel → R.Local z → moment R finish ≤ C := by
  let f : Empty → Table (Fin k) → ℝ := Empty.elim
  let c : Empty → ℝ := Empty.elim
  let K : Loci k := fun _ _ => univ
  have hr (n) (l : Fin k → Fin n) (x) (_ : x ∈ K n l) (_ : Spaced x)
      (_ : ∀ i, f i (x ∘ l) = c i) : rankBudget (onLabels l f) standard x := by
    intro E he
    refine le_trans ?_ (rank_mono subset_union_right)
    rw [Fintype.card_eq_zero,zero_add]
    exact le_trans (Nat.add_le_add_left (min_le_min_left _ (by decide : 1 ≤ 3)) _)
      (contact_rank he)
  obtain ⟨ε,C,_,_,h⟩ := rank_moment (K := K) (f := f) (c := c)
    (fun _ _ => isClosed_univ) (fun _ _ _ _ _ i => Empty.elim i) hr
  have hw : Tiny c ε := fun i => Empty.elim i
  refine ⟨ENNReal.ofReal C,ENNReal.ofReal_ne_top,fun z R hm hl => ?_⟩
  have hb : R.Band z K f c c := ⟨hm,hl,fun _ _ _ _ => ⟨fun i => Empty.elim i,
    fun _ _ _ _ _ _ => trivial⟩⟩
  simpa using h c hw z R hb

theorem extended_all (k : ℕ) [NeZero k] (hd : 0 < δ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ v, 0 ≤ v → ∀ z (l : Face (Fin k)),
      moment (ExtendedCircle z l δ v) finish ≤ C * ENNReal.ofReal v := by
  obtain ⟨ε,C,he,hC,h⟩ := extended_moment k hd
  obtain ⟨D,hD,hu⟩ := all_label_moment k
  let g := fun (v : ℝ) (i : Point × Face (Fin k)) => moment (ExtendedCircle i.1 i.2 δ v) finish
  obtain ⟨L,hL,hb⟩ := extend_linear (f := g)
    ⟨ε,he,ENNReal.ofReal C,ENNReal.ofReal_ne_top,fun v hv i =>
      (h i.1 i.2 v hv).trans_eq (ENNReal.ofReal_mul hC.le)⟩
    ⟨D,hD,fun v _ i => hu i.1 _ (extended_meas _ _ _ _) (fun _ _ hx => hx.win)⟩
  exact ⟨L,hL,fun v hv z l => hb v hv (z,l)⟩

theorem Candidate.finish_eq {z v q X} (h : Candidate z v q X) : finish q = lastTime q := by
  apply le_antisymm _ (before_finish q 3)
  refine Finset.sup'_le _ _ fun j _ => ?_
  cases j using Fin.lastCases with
  | last => exact le_rfl
  | cast j => exact h.latest j

theorem Candidate.extended {z v q X} (h : Candidate z v q X) :
    ExtendedCircle z Fin.castSucc (1/2) v q X := by
  refine ⟨h.local,h.frame,h.band,fun j _ => ?_⟩
  obtain ⟨hr,w,hw⟩ := h.frame
  cases j using Fin.lastCases with
  | last => exact hr.1.trans h.outside.1
  | cast i => exact hr.1.trans_eq (hw.radial i).symm

theorem filled_by_belts :
    ∃ C : ℝ, 0 < C ∧ ∀ z v, 0 ≤ v →
      moment (Candidate z v) lastTime ≤ ENNReal.ofReal (C*v) ∧
      ∀ S : ℝ, 0 < S →
        number (Rule.after (Candidate z v) lastTime S) ≤
          ENNReal.ofReal (C*v*S^(-timePower)) := by
  obtain ⟨C,hC,h⟩ := extended_all 4 (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨C.toReal+1,by positivity,fun z v hv => ?_⟩
  have hm : moment (Candidate z v) lastTime ≤ ENNReal.ofReal ((C.toReal+1)*v) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    refine le_trans ?_ ((h _ hv z Fin.castSucc).trans (mul_le_mul_left
      ((ENNReal.ofReal_toReal hC).symm.le.trans
        (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))) _))
    apply lintegral_mono
    intro ω
    apply tally_mono (R := Candidate z v) (U := ExtendedCircle z Fin.castSucc (1/2) v)
      (f := id) (fun _ _ hh => hh.extended)
    intro q _ hq
    simp only [Function.comp_apply,id,hq.finish_eq,le_refl]
  refine ⟨hm,fun S hs => ?_⟩
  rw [ENNReal.ofReal_mul (mul_nonneg (by positivity : 0 ≤ C.toReal+1) hv)]
  exact (after_le _ _ hs).trans (mul_le_mul_left hm _)

end RsaFormal.ForceFront.DiskDecision
