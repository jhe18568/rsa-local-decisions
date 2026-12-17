import SoftShelteringPoissonRain.Saturation.Measurable

/-! # A backward-chain probability directly from finite Poisson deletion -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

variable {S : Scene} {X Y : Sky} {p q : Atom} {n m : ℕ}

/-- A root proposal in B followed by n strictly earlier conflicts. -/
def reaches (S : Scene) (X B : Sky) (n : ℕ) := ∃ q ∈ X, q ∈ B ∧ chain S X n q

theorem reaches_meas (S : Scene) {B : Sky} (hb : MeasurableSet B) (n : ℕ) :
    MeasurableSet {ω | reaches S (raw ω) B n} :=
  (search measurable_id ((hb.mem.comp measurable_snd).and (chain_meas S n))).setOf

theorem chain_past (hp : ∀ q ∈ X, q.2 < p.2 → q ∈ Y) (hc : chain S X n p) :
    chain S Y n p := by
  induction n generalizing p with
  | zero => trivial
  | succ n ih =>
    obtain ⟨q,hq,h,hc⟩ := hc
    exact ⟨q,hp _ hq h.1,h,ih (fun z hz he => hp z hz (he.trans h.1)) hc⟩

theorem chain_delete (x : Row Pose (m+1)) (j : Fin (m+1))
    (hc : chain S (pts ⟨_,x⟩) n (x j)) : chain S (pts (rest x j)) n (x j) := by
  refine chain_past ?_ hc
  rintro q ⟨i,rfl⟩ ht
  have hn : i ≠ j := fun h => ht.ne (congrArg (fun l => (x l).2) h)
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hn
  exact ⟨k,rfl⟩

theorem chain_tag (S : Scene) (n : ℕ) :
    Measurable (fun z : Atom × Rain => chain S (pts z.2) n z.1) := by
  have h := (chain_meas S n).comp (f := fun z : Atom × Rain => (tag z.2,z.1))
    ((tag_meas.comp measurable_snd).prodMk measurable_fst)
  simpa only [Function.comp_def,raw_tag] using h

variable (S) (μ : Measure Atom) [IsFiniteMeasure μ]

/-- A union bound over the first label, retaining only the earlier
witness chain in the deleted rain. -/
theorem reach_step {B : Sky} (hb : MeasurableSet B) (n : ℕ) :
    process μ {a | reaches S (pts a) B n} ≤
      ∫⁻ q in B, process μ {a | chain S (pts a) n q} ∂μ := by
  let A := {a | reaches S (pts a) B n}
  let C := {z : Atom × Rain | z.1 ∈ B ∧ chain S (pts z.2) n z.1}
  let f : Atom × Rain → ℝ≥0∞ := C.indicator 1
  have ha : MeasurableSet A := by
    have h := (reaches_meas S hb n).preimage tag_meas
    simpa only [preimage_ofPred_eq,raw_tag] using h
  have hc : MeasurableSet C := (hb.preimage measurable_fst).inter (chain_tag S n).setOf
  have hf : Measurable f := measurable_one.indicator hc
  have he (q : Atom) : (∫⁻ a, f (q,a) ∂process μ) =
      B.indicator (fun q => process μ {a | chain S (pts a) n q}) q := by
    have eq : (fun a => f (q,a)) = (Prod.mk q ⁻¹' C).indicator 1 := by
      ext; simp [f,indicator]
    rw [eq,lintegral_indicator_one (hc.preimage measurable_prodMk_left)]
    by_cases h : q ∈ B <;> simp [C,indicator,h,preimage]
  rw [← lintegral_indicator_one ha,← lintegral_indicator hb]
  simp_rw [← he]
  rw [← process_mecke μ hf]
  apply lintegral_mono
  intro a
  by_cases ha' : a ∈ A
  · obtain ⟨m,x⟩ := a
    rw [indicator_of_mem ha',Pi.one_apply]
    obtain ⟨_,⟨j,rfl⟩,h,hc'⟩ := ha'
    cases m with
    | zero => exact Fin.elim0 j
    | succ m =>
      rw [deletionSum]
      apply le_trans _ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ j))
      have he' : (x j,rest x j) ∈ C := ⟨h,chain_delete x j hc'⟩
      exact (indicator_of_mem he' (1 : Atom × Rain → ℝ≥0∞)).symm.le
  · rw [indicator_of_notMem ha']
    exact bot_le

end RsaFormal.ForceFront.Saturation
