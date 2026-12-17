import SoftShelteringPoissonRain.Positive.Transport

/-! # Time shift of the entire independent future and all chronological decisions -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

variable {S : Scene} {Ω C : Set Pose} {X : Sky} {t : ℝ}

theorem mapped_winners {g : Atom → Atom} (h : ∀ p q, pred S (g p) (g q) ↔ pred S p q)
    (X : Sky) : winnersAt S (g '' X) = g '' winnersAt S X := by
  have h₁ (n p) : chain S (g '' X) n (g p) ↔ chain S X n p := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih =>
      rw [chain,chain]
      exact ⟨by rintro ⟨_,⟨q,hq,rfl⟩,he,hh⟩; exact ⟨q,hq,(h _ _).mp he,(ih _).mp hh⟩,
        fun ⟨q,hq,he,hh⟩ => ⟨_,⟨q,hq,rfl⟩,(h _ _).mpr he,(ih _).mpr hh⟩⟩
  have h₂ (n p) : decideAt S (g '' X) n (g p) ↔ decideAt S X n p := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih =>
      rw [decideAt,decideAt]
      exact not_congr ⟨by rintro ⟨_,⟨q,hq,rfl⟩,he,hh⟩; exact ⟨q,hq,(h _ _).mp he,(ih _).mp hh⟩,
        fun ⟨q,hq,he,hh⟩ => ⟨_,⟨q,hq,rfl⟩,(h _ _).mpr he,(ih _).mpr hh⟩⟩
  have he (p) : chosen S (g '' X) (g p) ↔ chosen S X p := by simp only [chosen,h₁,h₂]
  ext p
  exact ⟨by rintro ⟨⟨q,hq,rfl⟩,h⟩; exact ⟨q,⟨hq,(he q).mp h⟩,rfl⟩,
    by rintro ⟨q,⟨hq,h⟩,rfl⟩; exact ⟨⟨q,hq,rfl⟩,(he q).mpr h⟩⟩

def delay (t : ℝ) (p : Atom) : Atom := (p.1,p.2+t)

theorem delay_preserves (ho : MeasurableSet Ω) (ht : 0 ≤ t) :
    MeasurePreserving (delay t) (intensity Ω) ((intensity Ω).restrict (earlier t)ᶜ) := by
  have hm : MeasurePreserving (delay t) ambient ambient :=
    (MeasurePreserving.id _).prod (measurePreserving_add_right volume t)
  have he : delay t ⁻¹' (Ω ×ˢ Ioi t) = Ω ×ˢ Ioi 0 := by ext; simp [delay]
  have hz : (earlier t)ᶜ ∩ (Ω ×ˢ Ioi (0:ℝ)) =ᵐ[ambient] Ω ×ˢ Ioi t := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (atomless_time t)] with p hp
    apply propext
    have hn : p.2 ≠ t := hp
    exact ⟨fun h => ⟨h.2.1,lt_of_le_of_ne (le_of_not_gt (show ¬ p.2 < t from h.1)) hn.symm⟩,
      fun h => ⟨(show t < p.2 from h.2).not_gt,h.1,ht.trans_lt h.2⟩⟩
  rw [intensity,Measure.restrict_restrict (earlier_meas t).compl,Measure.restrict_congr_set hz,← he]
  exact hm.restrict_preimage (ho.prod measurableSet_Ioi)

theorem delay_hit (S : Scene) (C : Set Pose) (t : ℝ) (X : Sky) :
    struck S C (delay t '' X) ↔ struck S C X := by
  have h (p q) : pred S (delay t p) (delay t q) ↔ pred S p q := by simp [pred,delay]
  rw [struck,mapped_winners h]
  exact ⟨by rintro ⟨_,⟨q,hq,rfl⟩,hc⟩; exact ⟨q,hq,hc⟩,
    fun ⟨p,hp,hc⟩ => ⟨_,⟨p,hp,rfl⟩,hc⟩⟩

theorem fresh_hit (S : Scene) (ho : MeasurableSet Ω) (hc : MeasurableSet C) (ht : 0 ≤ t) :
    (fresh Ω t).real {ω | struck S C (raw ω)} = hitProb S Ω C ⊤ := by
  have he := transport (P := struck S C) (delay_preserves ho ht) (struck_meas S hc).mem
  simp only [delay_hit] at he
  rw [hit_probability S ho hc,active_all,measureReal_def,measureReal_def]
  simp only [inter_univ,fresh,law,he]

theorem renewed (S : Scene) (ho : MeasurableSet Ω) (hc : MeasurableSet C)
    (ht : 0 ≤ t) (Y : Set Pose) :
    (fresh Ω t).real {ω | struck S C (raw ω ∩ legalFuture S Y)} =
      opportunity S Ω C Y := by
  have hb : MeasurableSet (leftOver S Ω Y) := ho.inter (allowed_meas _ _)
  have he : ((intensity Ω).restrict (earlier t)ᶜ).restrict (legalFuture S Y) =
      (intensity (leftOver S Ω Y)).restrict (earlier t)ᶜ := by
    rw [intensity,intensity,Measure.restrict_restrict (legalFuture_closed _ _).measurableSet,
      Measure.restrict_restrict ((legalFuture_closed _ _).measurableSet.inter (earlier_meas t).compl),
      Measure.restrict_restrict (earlier_meas t).compl]
    congr 1
    ext p
    simp only [mem_inter_iff,mem_prod,leftOver,allowed_mem,legalFuture,mem_ofPred_eq]
    tauto
  have hm : MeasurePreserving (cut (legalFuture S Y)) (fresh Ω t) (fresh (leftOver S Ω Y) t) := by
    have h := cut_law_raw ((intensity Ω).restrict (earlier t)ᶜ)
      (legalFuture_closed S Y).measurableSet
    simp only [he] at h
    exact h
  have hb' : MeasurableSet (leftOver S C Y) := hc.inter (allowed_meas S Y)
  rw [opportunity,← fresh_hit S hb hb' ht,measureReal_def,
    measureReal_def,← hm.measure_preimage (struck_meas S hb').nullMeasurableSet]
  apply congrArg ENNReal.toReal
  refine congrArg (fresh Ω t) (Set.ext fun ω => ?_)
  simp only [mem_preimage,mem_ofPred_eq,raw_cut]
  exact ⟨fun ⟨p,hp,hc⟩ => ⟨p,hp,hc,(allowed_mem _ _ _).mpr hp.1.2⟩,
    fun ⟨p,hp,hc⟩ => ⟨p,hp,hc.1⟩⟩

end RsaFormal.ForceFront.Positive
