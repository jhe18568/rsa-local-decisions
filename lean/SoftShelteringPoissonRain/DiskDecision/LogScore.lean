import SoftShelteringPoissonRain.DiskDecision.OutsideLabels

/-! # Measuring the logarithmic time sum for a possibly random shared cutoff -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {z : Point} {X : Sky} {I : Finset ℕ} {b : ℝ≥0∞} {t : ℝ}

theorem logScore_gt :
    b < logScore z I X t ↔ ∃ n, ∃ q : RowT n, range q ⊆ X ∧
      (∀ i, q i ∈ ringMembers z I X t) ∧ Function.Injective q ∧
        b < ∑ i, ENNReal.ofReal (lateLog (q i)) := by
  constructor
  · rw [logScore,ENNReal.tsum_eq_iSup_sum,lt_iSup_iff]
    rintro ⟨s,hs⟩
    let q := fun k : Fin s.card => (s.equivFin.symm k).val.val
    have hq (k) : q k ∈ ringMembers z I X t := (s.equivFin.symm k).val.2
    refine ⟨_,q,range_subset_iff.mpr (fun k => (hq k).1.1.1),hq,?_,?_⟩
    · exact fun i j he => s.equivFin.symm.injective (Subtype.ext (Subtype.ext he))
    · have he := s.equivFin.symm.sum_comp (fun a : ↥s => ENNReal.ofReal (lateLog a.val.val))
      rw [Finset.univ_eq_attach,Finset.sum_attach s
        (fun p => ENNReal.ofReal (lateLog p.val))] at he
      exact hs.trans_eq he.symm
  · rintro ⟨n,q,_,hq,hi,hb⟩
    let e : Fin n ↪ ↥(ringMembers z I X t) :=
      ⟨fun i => ⟨q i,hq i⟩,fun _ _ he => hi (congrArg Subtype.val he)⟩
    exact hb.trans_le (by
      refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.univ.map e))
      rw [Finset.sum_map]
      exact le_rfl)

theorem lateLog_meas : Measurable lateLog := (measurable_const.add measurable_snd).log

theorem ringMembers_meas (z I) {f : Sample → ℝ} (hf : Measurable f) :
    Measurable (fun u : Sample × Atom => u.2 ∈ ringMembers z I (raw u.1) (f u.1)) := by
  have he (u : Sample × Atom) : u.2 ∈ observed z (raw u.1) ↔
      u.2 ∈ winnersAt (arena z) (raw (cut (space plane) u.1)) := by rw [raw_cut]; rfl
  have hw (i) : MeasurableSet (fringe z i) := (ball_meas _ _).diff (ball_meas _ _)
  unfold ringMembers
  simp only [mem_ofPred_eq,he]
  refine (winner_joint z ((cut_meas (show MeasurableSet (space plane) from
    plane_meas.preimage measurable_fst)).comp measurable_fst) measurable_snd).and ?_
  exact (Measurable.exists fun i =>
    measurable_const.and ((hw i).mem.comp measurable_snd.fst)).and
      (measurableSet_le measurable_snd.snd (hf.comp measurable_fst)).mem

theorem logScore_meas (z I) {f : Sample → ℝ} (hf : Measurable f) :
    Measurable (fun x => logScore z I (raw x) (f x)) := by
  apply measurable_of_Ioi
  intro a
  simp only [preimage,Ioi,mem_ofPred_eq,logScore_gt]
  refine (Measurable.exists fun n => select_n n measurable_id
    (A := fun ω q => (∀ i, q i ∈ ringMembers z I (raw ω) (f ω)) ∧ Function.Injective q ∧
        a < ∑ i, ENNReal.ofReal (lateLog (q i))) ?_).setOf
  have hq (i : Fin n) : Measurable (fun u : Sample × RowT n => u.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hu : Measurable (fun u : Sample × RowT n => ∀ i j, u.2 i = u.2 j → i = j) :=
    Measurable.forall fun i => Measurable.forall fun j =>
      (measurableSet_eq_fun (hq i) (hq j)).mem.imp measurable_const
  exact (Measurable.forall fun i => (ringMembers_meas z I hf).comp
    (measurable_fst.prodMk (hq i))).and (hu.and (measurableSet_lt measurable_const
      (Finset.univ.measurable_fun_sum fun i _ => (lateLog_meas.comp (hq i)).ennreal_ofReal)).mem)

theorem ringWeight_meas (z I) {f : Sample → ℝ} (hf : Measurable f) :
    Measurable (fun x => ringWeight z I (raw x) (f x)) :=
  ((measurable_const.mul (logScore_meas z I hf).ennreal_toReal).exp).ennreal_ofReal

theorem weighted_exterior (I : Finset ℕ) (hi : ∀ i ∈ I, 0 < i) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (z : Point) (n : ℕ) (y : Fin n)
      (A : Set (RowT n)) (g : RowT n → ℝ≥0∞) (τ : Sample → ℝ),
      MeasurableSet A → Measurable g →
      (∫⁻ ω, tally (designated z 0 y A) id g (raw ω) * ringWeight z I (raw ω) (τ ω)
          ∂storm) ≤ comparison z 0 A g * K := by
  obtain ⟨a,C,ha⟩ := risk_bound
  refine ⟨majorantCost C I,majorant_finite ha.finite _,?_⟩
  intro z n y A g τ hA hg
  refine le_trans ?_ ((exterior_comparison y hA hg (majorant_outside ha.small z hi)).trans
    (mul_le_mul_right (majorant_bound ha z I) _))
  apply lintegral_mono_ae
  filter_upwards [plane_regular z,generic_marks] with ω hr he
  exact mul_le_mul_right (weight_bound ha hr he I (τ ω)) _

end RsaFormal.ForceFront.DiskDecision
