import SoftShelteringPoissonRain.Fluctuation.Lattice.Coupling

/-! # Replacing the two reads one at a time with no assumption on the errors -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

variable {A B D : Set Sample} {e : ℝ}

theorem difference_one (ha : storm.real (A \ D) ≤ e)
    (B : Set Sample) : storm.real (A ∩ B) - storm.real (D ∩ B) ≤ e := by
  have h : A ∩ B ⊆ (A \ D) ∪ (D ∩ B) := by
    rintro ω ⟨ha,hb⟩
    by_cases h : ω ∈ D
    · exact .inr ⟨h,hb⟩
    · exact .inl ⟨ha,h⟩
  exact sub_le_iff_le_add.mpr ((measureReal_mono h).trans
    ((measureReal_union_le _ _).trans (add_le_add ha le_rfl)))

theorem replace_left (hb : MeasurableSet B)
    (he : storm.real (A \ D) ≤ e) (hf : storm.real (D \ A) ≤ e) :
    |cov A B - cov D B| ≤ e := by
  have h₁ := difference_one he B
  have h₂ := difference_one hf B
  have h₃ := difference_one he Bᶜ
  have h₄ := difference_one hf Bᶜ
  have h₅ := measureReal_inter_add_sdiff (μ := storm) (s := A) hb
  have h₆ := measureReal_inter_add_sdiff (μ := storm) (s := D) hb
  rw [← Set.sdiff_eq,← Set.sdiff_eq] at h₃ h₄
  have hw := measureReal_le_one (μ := storm) (s := B)
  have hn := measureReal_nonneg (μ := storm) (s := B)
  rw [cov,cov,abs_le]
  constructor
  · linarith only [h₅,h₆,mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hw),
      mul_le_mul_of_nonneg_right (show -(storm.real (A \ B)-storm.real (D \ B)) ≥ -e from
        neg_le_neg h₃) hn,congrArg (· * storm.real B) h₅,congrArg (· * storm.real B) h₆]
  · linarith only [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hw),
      mul_le_mul_of_nonneg_right h₄ hn,congrArg (· * storm.real B) h₅,
      congrArg (· * storm.real B) h₆]

namespace Grid

variable {S : Scene} {z y : Point} {d : ℝ} {n : ℕ} {C H : Set Pose} {T : ℝ≥0∞}

theorem single_error (S : Scene) (hs : C ⊆ poses z d)
    (n T) (hb : MeasurableSet B) :
    |cov (hitEvent S plane C T) B - cov (hitEvent S (patch z d n) C T) B| ≤
      errorProb S z d n T := by
  refine replace_left hb (real_mono_ae ?_) (real_mono_ae ?_)
  · exact plane_support.mono fun _ hp h => disagree_of_event hp hs fun he => h.2 (he.mp h.1)
  · exact plane_support.mono fun _ hp h => disagree_of_event hp hs fun he => h.2 (he.mpr h.1)

theorem crop_reads (S : Scene) (Ω C T) : ReadsPart (space Ω) (fun X => eventAt S Ω C T X) := by
  intro X
  simp only [eventAt,inter_assoc,inter_self]

theorem crops (S : Scene) (hc : MeasurableSet C) (hh : MeasurableSet H)
    (hs : width d n ≤ dist z y) (T) :
    cov (hitEvent S (patch z d n) C T) (hitEvent S (patch y d n) H T) = 0 := by
  have he := independent ((patch_meas _ _ _).preimage measurable_fst)
    (crop_disjoint hs) (event_meas S (patch_meas _ _ _) hc T)
      (event_meas S (patch_meas _ _ _) hh T) (crop_reads S _ C T) (crop_reads S _ H T)
  unfold cov hitEvent
  rw [measureReal_def,he,ENNReal.toReal_mul]
  exact sub_self _

theorem far (S : Scene) (hc : MeasurableSet C) (hh : MeasurableSet H) (hc' : C ⊆ poses z d)
    (hh' : H ⊆ poses y d) (hs : width d n ≤ dist z y) (T) :
    |K S plane C H T| ≤ errorProb S z d n T + errorProb S y d n T := by
  have h₁ := single_error S hc' n T (event_meas S plane_meas hh T)
  have h₂ := single_error S hh' n T (event_meas S (patch_meas z d n) hc T)
  rw [cov_sym,cov_sym (hitEvent S (patch y d n) H T),crops S hc hh hs,sub_zero] at h₂
  unfold K
  linarith only [(abs_sub_abs_le_abs_sub _ _).trans h₁,h₂]
end Grid

end RsaFormal.ForceFront.Fluctuation
