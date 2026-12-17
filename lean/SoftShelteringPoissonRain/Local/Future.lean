import SoftShelteringPoissonRain.Local.Grid

/-! # The remaining table after a physical time cut -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Local
open Window

variable {S : Scene}

open Midpoint

variable {h : ℝ} {f : Test} {C : ℝ}

abbrev Rain := Record Pose

def timeChange (σ : ℝ → ℝ) (a : Rain) : Rain :=
  ⟨a.1,fun i => ((a.2 i).1,σ (a.2 i).2)⟩

theorem timeChange_meas {σ : ℝ → ℝ} (hs : Measurable σ) : Measurable (timeChange σ) :=
  measurable_on_layers fun n => (measurable_layer n).comp (Measurable.of_eval fun i =>
    (measurable_pi_apply i).fst.prodMk (hs.comp (measurable_pi_apply i).snd))

/-- The deterministic clock map acts on the factorial reference table.
This does not change the arrival order used in the construction of RSA. -/
theorem map_tables {μ ν : Measure (Drop Pose)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {σ : ℝ → ℝ} (hm : Measurable σ)
    (hs : MeasurePreserving (fun q : Drop Pose => (q.1,σ q.2)) μ ν) :
    MeasurePreserving (timeChange σ) (tables μ) (tables ν) := by
  refine ⟨timeChange_meas hm, Measure.ext_of_lintegral _ (fun f hf => ?_)⟩
  rw [lintegral_map hf (timeChange_meas hm),
    tables_integral μ (f := fun a => f (timeChange σ a)) (hf.comp (timeChange_meas hm)),
    tables_integral ν hf]
  congr 1
  funext n
  have he := measurePreserving_pi (fun _ : Fin n => μ) (fun _ => ν)
    (f := fun _ q => (q.1,σ q.2)) (fun _ => hs)
  exact congrArg (_ * ·) (he.lintegral_comp (hf.comp (measurable_layer n)))

def out (a : Rain) := cfg (poses a)

theorem out_mem (a : Rain) (p) : p ∈ out a ↔ ∃ i, (a.2 i).1 = p := cfg_mem (poses a) p

def eligibleAfter (S : Scene) (Y : State) (t : ℝ) (a : Rain) : Prop :=
  compatible S.window.C a ∧ inside (free S Y ×ˢ Ioo t S.T) a

def burden (S : Scene) (Y : State) (a : Rain) :=
  ∫ p in free S Y, S.window.full.block a p ∂S.window.μ

theorem burden_bounds (S : Scene) (Y : State) (a : Rain) :
    burden S Y a ∈ Icc 0 (S.T * total S) := by
  have hn : 0 ≤ burden S Y a :=
    integral_nonneg fun p => ((S.window.full.block a).bounds p).1
  have hu := int_set_bound (μ := S.window.μ) (g := S.window.full.block a)
    (free_meas S Y) (C := S.T) (fun p _ =>
      (abs_of_nonneg ((S.window.full.block a).bounds p).1).trans_le
        ((S.window.full.block a).bounds p).2)
  exact ⟨hn,(le_abs_self _).trans (hu.trans (mul_le_mul_of_nonneg_left
    (vol_bounds S Y).2 S.pos.le))⟩

theorem burden_meas (S : Scene) :
    Measurable fun z : CloudP × Rain => burden S (cfg z.1) z.2 := by
  have hp := (block_param S.window.full).comp (show Measurable
    (fun z : (CloudP × Rain) × Pose => (z.1.2,z.2)) from measurable_fst.snd.prodMk measurable_snd)
  have hm : Measurable (fun z : (CloudP × Rain) × Pose =>
      if z.2 ∈ free S (cfg z.1.1) then S.window.full.block z.1.2 z.2 else 0) :=
    Measurable.ite ((free_joint S).preimage (measurable_fst.fst.prodMk measurable_snd))
      hp measurable_const
  have h (Y : State) (a : Rain) : burden S Y a =
      ∫ p, if p ∈ free S Y then S.window.full.block a p else 0 ∂S.window.μ :=
    (integral_indicator (free_meas S Y)).symm
  simp_rw [h]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem eligibleAfter_joint (S : Scene) :
    MeasurableSet {z : (ℝ × CloudP) × Rain | eligibleAfter S (cfg z.1.2) z.1.1 z.2} := by
  refine ((compatible_meas S.window.C).preimage measurable_snd).inter ?_
  apply measurable_cloud_sections
  intro n
  change MeasurableSet {z : (ℝ × CloudP) × (Fin n → Drop Pose) |
    ∀ i, (z.2 i).1 ∈ free S (cfg z.1.2) ∧ z.1.1 < (z.2 i).2 ∧ (z.2 i).2 < S.T}
  apply Measurable.setOf
  apply Measurable.forall
  intro i
  have hi : Measurable (fun z : (ℝ × CloudP) × (Fin n → Drop Pose) => z.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact ((free_joint S).mem.comp (measurable_fst.snd.prodMk hi.fst)).and
    ((measurableSet_lt measurable_fst.fst hi.snd).mem.and (measurableSet_lt hi.snd measurable_const).mem)

/-- Unnormalised future weight. Its clock runs from 0 even for an output
starting after t. The deterministic factor exp(t · vol) is introduced later. -/
def term (S : Scene) (σ : ℝ → ℝ) (f : Test) (t : ℝ) (Y : State) (a : Rain) :=
  if eligibleAfter S Y t a then
    Real.exp (-burden S Y (timeChange σ a)) * f (Y ∪ out a) else 0

def future (S : Scene) (σ : ℝ → ℝ) (f : Test) (t : ℝ) (Y : State) :=
  ∫ a, term S σ f t Y a ∂tables S.window.spacetime

theorem term_joint (S : Scene) {σ} (hm : Measurable σ) (hf : Reads f) :
    Measurable fun z : (ℝ × CloudP) × Rain =>
      term S σ f z.1.1 (cfg z.1.2) z.2 := by
  exact Measurable.ite (eligibleAfter_joint S)
    (((burden_meas S).comp (measurable_fst.snd.prodMk
      ((timeChange_meas hm).comp measurable_snd))).neg.exp.mul
        (hf.join.comp (measurable_fst.snd.prodMk (poses_meas.comp measurable_snd)))) measurable_const

theorem term_meas (S : Scene) {σ} (hm : Measurable σ) (hf : Reads f) (t : ℝ) (Y : State) :
    Measurable (term S σ f t Y) := by
  obtain ⟨a,rfl⟩ := cfg_exists Y
  have h := (term_joint S hm hf).comp (measurable_prodMk_left (x := (t,a)))
  exact h

theorem future_joint (S : Scene) {σ} (hm : Measurable σ) (hf : Reads f) :
    Measurable fun z : ℝ × CloudP => future S σ f z.1 (cfg z.2) :=
  (term_joint S hm hf).stronglyMeasurable.integral_prod_right'.measurable

theorem future_reads (S : Scene) {σ} (hm : Measurable σ) (hf : Reads f) (t : ℝ) :
    Reads (future S σ f t) := by
  have h := (future_joint S hm hf).comp (measurable_prodMk_left (x := t))
  exact h

theorem future_param (S : Scene) {σ} (hm : Measurable σ) (hf : Reads f) (Y : State) :
    Measurable fun z : ℝ × Pose => future S σ f z.1 (insert z.2 Y) := by
  obtain ⟨a,rfl⟩ := cfg_exists Y
  simp_rw [← cfg_push]
  have hb := push_meas.comp (show Measurable (fun z : ℝ × Pose => (z.2,a))
    from measurable_snd.prodMk measurable_const)
  have he := (future_joint S hm hf).comp (measurable_fst.prodMk hb)
  exact he

theorem term_bound (S : Scene) (σ) (hf : Bdd f C) (t Y a) : |term S σ f t Y a| ≤ C := by
  unfold term
  split
  · rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (burden_bounds S Y _).1))).trans (hf _)
  · simpa using hf.nonneg

def tableSize (S : Scene) := (tables S.window.spacetime).real univ

theorem future_bound (S : Scene) (σ) (hf : Bdd f C) (t) :
    Bdd (future S σ f t) (C * tableSize S) := by
  intro Y
  rw [future, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun a =>
    (Real.norm_eq_abs _).trans_le (term_bound S σ hf t Y a))

theorem term_int (S : Scene) {σ} (hm : Measurable σ) (hf : Regular f) (t Y) :
    Integrable (term S σ f t Y) (tables S.window.spacetime) :=
  int_abs (term_meas S hm hf.1 t Y) (term_bound S σ hf.2.choose_spec t Y)

theorem future_constT (S : Scene) (σ) (f : Test) (Y : State) :
    future S σ f S.T Y = Real.exp (-(S.T * vol S Y)) * f Y := by
  let c := Real.exp (-(S.T * vol S Y)) * f Y
  have he : term S σ f S.T Y = (voidEvent univ).indicator (fun _ => c) := by
    funext a
    obtain ⟨n,v⟩ := a
    cases n with
    | zero =>
      have ha : eligibleAfter S Y S.T ⟨0,v⟩ :=
        ⟨fun i => i.elim0,fun i => i.elim0⟩
      have h0 : (⟨0,v⟩ : Rain) ∈ voidEvent univ := fun i => i.elim0
      have hq (p) : S.window.full.block (timeChange σ ⟨0,v⟩) p = S.T :=
        S.window.full.block_eq _ (fun i => i.elim0)
      have hO : out ⟨0,v⟩ = ∅ := by ext p; simp [out_mem]
      rw [term,ite_eq_left ha,indicator_of_mem h0,hO,Finset.union_empty,burden]
      simp_rw [hq]
      rw [setIntegral_const,smul_eq_mul,mul_comm _ S.T]
      rfl
    | succ n =>
      have hn : ¬ eligibleAfter S Y S.T ⟨n+1,v⟩ := fun h =>
        (h.2 0).2.1.not_ge (h.2 0).2.2.le
      rw [term,ite_eq_right hn,indicator_of_notMem (show (⟨n+1,v⟩ : Rain) ∉ voidEvent univ from
        fun h => h 0 trivial)]
  rw [future,he,integral_indicator_const _ (void_meas MeasurableSet.univ),Measure.real,
    tables_void _ MeasurableSet.univ,sub_self,Real.exp_zero,ENNReal.ofReal_one,
    ENNReal.toReal_one,one_smul]

theorem future_positive (S : Scene) {σ} (hm : Measurable σ) (t : ℝ) (Y : State) :
    Real.exp (-(S.T * total S)) ≤ future S σ (fun _ => 1) t Y := by
  have hg := Regular.const 1
  have h : future S σ (fun _ => 1) S.T Y ≤ future S σ (fun _ => 1) t Y := by
    apply integral_mono (term_int S hm hg _ _) (term_int S hm hg _ _)
    intro a
    dsimp only [term]
    split
    · rename_i he
      have h' : eligibleAfter S Y t a := ⟨he.1,fun i => ((he.2 i).2.1.not_ge (he.2 i).2.2.le).elim⟩
      rw [ite_eq_left h']
    · split <;> positivity
  rw [future_constT,mul_one] at h
  exact (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (vol_bounds S Y).2
    S.pos.le))).trans h

end RsaFormal.ForceFront.Local
