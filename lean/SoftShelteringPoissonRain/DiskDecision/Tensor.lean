import SoftShelteringPoissonRain.DiskDecision.Insertion

/-! # Projecting a tuple to relative positions and true times -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {n : ℕ}

def coords (z : Point) (q : RowT n) : Table (Fin n) := fun i => (q i).1.2-z

def stamps (q : RowT n) : Fin n → ℝ := fun i => (q i).2

def oriented (n : ℕ) := univ.pi (fun _ : Fin n => space plane)

@[fun_prop] theorem coords_meas (z : Point) : Measurable (coords (n := n) z) :=
  Measurable.of_eval fun i => (measurable_pi_apply i).fst.snd.sub_const _

@[fun_prop] theorem stamps_meas : Measurable (stamps (n := n)) :=
  Measurable.of_eval fun i => (measurable_pi_apply i).snd

theorem oriented_meas (n) : MeasurableSet (oriented n) :=
  MeasurableSet.univ_pi fun _ => plane_meas.preimage measurable_fst

theorem project_one (z : Point) :
    MeasurePreserving (fun p : Atom => (p.1.2-z,p.2)) (base.restrict (space plane))
      (volume.prod times) := by
  have ha : IsProbabilityMeasure (orientMeasure.restrict (Icc 0 (2*π))) :=
    ⟨by rw [Measure.restrict_apply_univ,Disk.angle_mass]⟩
  have he : space plane = plane ×ˢ (univ : Set ℝ) := by ext; simp [space]
  rw [split_base,he,← Measure.prod_restrict,Measure.restrict_univ,poseMeasure,plane,
    ← Measure.prod_restrict,Measure.restrict_univ]
  exact ((measurePreserving_sub_right volume z).comp measurePreserving_snd).prod
    (MeasurePreserving.id _)

theorem project_row (z : Point) (n : ℕ) :
    MeasurePreserving (fun q : RowT n => (coords z q,stamps q))
      ((iidArray base n).restrict (oriented n))
      ((volume : Measure (Table (Fin n))).prod (iidArray times n)) := by
  have hp := measurePreserving_pi (fun _ : Fin n => base.restrict (space plane))
    (fun _ => volume.prod times) (f := fun _ (p : Atom) => (p.1.2-z,p.2))
    (fun _ => project_one z)
  have hu := measurePreserving_arrowProdEquivProdArrow Point ℝ (Fin n)
    (fun _ => volume) (fun _ => times)
  rw [oriented,iidArray,Measure.restrict_pi_pi,volume_pi]
  exact hu.comp hp

theorem time_product (n : ℕ) (f : Fin n → ℝ → ℝ≥0∞) (hm : ∀ i, Measurable (f i)) :
    (∫⁻ t, ∏ i, f i (t i) ∂iidArray times n) =
      ∏ i, ∫⁻ u, f i u ∂times := by
  induction n with
  | zero =>
    rw [iidArray,Measure.pi_of_empty _ (Fin.elim0 : Fin 0 → ℝ)]
    simp
  | succ n ih =>
    have he : Measurable (fun t : Fin (n+1) → ℝ => ∏ i, f i (t i)) :=
      Finset.measurable_fun_prod _ fun i _ => (hm i).comp (measurable_pi_apply i)
    have hc (x : ℝ) (t : Fin n → ℝ) :
        ∏ i, f i ((Fin.cons x t : Fin (n+1) → ℝ) i) = f 0 x * ∏ i, f i.succ (t i) := by
      rw [Fin.prod_univ_succ]
      simp
    rw [rows_integral times he,Fin.prod_univ_succ]
    have hm' : Measurable (fun t : Fin n → ℝ => ∏ i : Fin n, f i.succ (t i)) :=
      Finset.measurable_fun_prod _ (fun i _ => (hm i.succ).comp (measurable_pi_apply i))
    simp_rw [hc,lintegral_const_mul _ hm',
      ih (fun i => f i.succ) (fun i => hm i.succ)]
    exact lintegral_mul_const _ (hm _)

theorem split_charge {A : Set (RowT n)} {W : RowT n → Sky} {S : Set (Table (Fin n))}
    (z : Point) (ha : MeasurableSet A) (hw : ForbiddenMeas W)
    (hi : ∀ x ∈ A, Function.Injective x)
    {B : Sky} (hb : Bornology.IsBounded B) (hs : ∀ x ∈ A, range x ⊆ B)
    (hf : ∀ x ∈ A, base (W x) ≠ ⊤) (ho : A ⊆ oriented n) (hm : MeasurableSet S)
    (hS : ∀ q ∈ A, coords z q ∈ S)
    (f : Fin n → ℝ → ℝ≥0∞) (hf' : ∀ i, Measurable (f i)) (C : ℝ≥0∞)
    (hc : ∀ q ∈ A, ENNReal.ofReal (exp (-base.real (W q))) ≤ C * ∏ i, f i (stamps q i)) :
    storm {ω | occurs A W (raw ω)} ≤
      volume S * (C * ∏ i, ∫⁻ u, f i u ∂times) := by
  let g := fun v : Table (Fin n) × (Fin n → ℝ) =>
    (S ×ˢ univ).indicator (fun w : Table (Fin n) × (Fin n → ℝ) => C * ∏ i, f i (w.2 i)) v
  have hg : Measurable g := (measurable_const.mul (Finset.measurable_fun_prod _ fun i _ =>
    (hf' i).comp ((measurable_pi_apply i).comp measurable_snd))).indicator
      (hm.prod MeasurableSet.univ)
  refine (insertion ha hw hi hb hs hf).trans (le_trans (b :=
    ∫⁻ q in oriented n, g (coords z q,stamps q) ∂iidArray base n) ?_ ?_)
  · refine le_trans ?_ (lintegral_mono_set ho)
    exact setLIntegral_mono' ha fun q hq => by
      unfold g
      rw [indicator_of_mem (show (coords z q,stamps q) ∈ S ×ˢ univ from ⟨hS q hq,trivial⟩)]
      exact hc q hq
  · have hj : Measurable (fun w : Table (Fin n) × (Fin n → ℝ) => C * ∏ i, f i (w.2 i)) :=
      measurable_const.mul (Finset.measurable_fun_prod _
        fun i _ => (hf' i).comp ((measurable_pi_apply i).comp measurable_snd))
    have hi' : Measurable (fun w : Fin n → ℝ => ∏ i, f i (w i)) :=
      Finset.measurable_fun_prod _ fun i _ => (hf' i).comp (measurable_pi_apply i)
    rw [(project_row z n).lintegral_comp hg]
    unfold g
    rw [lintegral_indicator (hm.prod MeasurableSet.univ),← Measure.prod_restrict,
      Measure.restrict_univ,lintegral_prod _ hj.aemeasurable]
    simp only [lintegral_const,Measure.restrict_apply_univ]
    rw [lintegral_const_mul _ hi',time_product n f hf',mul_comm]

end RsaFormal.ForceFront.DiskDecision
