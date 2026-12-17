import SoftShelteringPoissonRain.DiskDecision.WideCost

/-! # The small-clearance alternative uses just three early original labels -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

def earlySet (h : ℝ) : Set (Table (Fin 3)) :=
  slice (locus 7 id univ) (oneRow (radiusScore id)) (oneRow (1/2)) (oneRow (2*h))

def earlyRows (z : Point) (h u : ℝ) :=
  {q : RowT 3 | coords z q ∈ earlySet h ∧
    ∀ i, q i ∈ ball z 7 ×ˢ Ioc 0 u}

def early (z : Point) (h u : ℝ) :=
  occurs (earlyRows z h u) (fun _ => ∅)

theorem earlySet_meas (h : ℝ) : MeasurableSet (earlySet h) :=
  (single_test 7 id).borel _

theorem earlyRows_meas (z h u) : MeasurableSet (earlyRows z h u) :=
  ((earlySet_meas h).preimage (coords_meas z)).inter
    (Measurable.forall fun i => ((ball_meas _ _).prod measurableSet_Ioc).mem.comp
      (measurable_pi_apply i)).setOf

theorem early_meas (z h u) : Measurable (fun ω => early z h u (raw ω)) :=
  occurs_meas (earlyRows_meas z h u) (show ForbiddenMeas (n := 3) (fun _ => ∅) from
    MeasurableSet.empty)

theorem early_reads (z h u) : ReadsPart (space (ball z 7)) (early z h u) :=
  occurs_reads (fun _ hh => range_subset_iff.mpr fun i => (hh.2 i).1)
    (fun _ _ => empty_subset _)

theorem empty_integral (u : ℝ) :
    (∫⁻ t, (Ioc (0:ℝ) u).indicator (fun _ => (1:ℝ≥0∞)) t ∂times) = ENNReal.ofReal u := by
  rw [lintegral_indicator measurableSet_Ioc,setLIntegral_const,one_mul,times,
    Measure.restrict_apply measurableSet_Ioc,inter_eq_self_of_subset_left Ioc_subset_Ioi_self,
    volume_Ioc,sub_zero]

theorem early_price (z h u) :
    storm {ω | early z h u (raw ω)} ≤ volume (earlySet h) * ENNReal.ofReal u^3 := by
  let f := fun _ : Fin 3 => (Ioc (0:ℝ) u).indicator (fun _ => (1:ℝ≥0∞))
  have hi (q) (hq : q ∈ earlyRows z h u) : Function.Injective q := by
    intro i j he
    exact (locus_iff.mp hq.1.1).2.1.injective (by unfold coords; rw [he])
  have hb : Bornology.IsBounded (ball z 7 ×ˢ Ioc 0 u) :=
    ((Disk.win_compact z 7).isBounded.subset (ball_sub _ _)).prod
      (isCompact_Icc.isBounded.subset Ioc_subset_Icc_self)
  have hf (i) : Measurable (f i) := measurable_const.indicator measurableSet_Ioc
  refine le_trans (split_charge z (earlyRows_meas z h u)
    (W := fun _ => ∅) MeasurableSet.empty hi hb (fun q h => range_subset_iff.mpr h.2)
    (fun _ _ => by simp) (fun q h i _ => (h.2 i).1.1) (earlySet_meas h)
    (fun q h => h.1) f hf 1 ?_) ?_
  · intro q hq
    have he (i) : f i (stamps q i) = 1 :=
      indicator_of_mem (show stamps q i ∈ Ioc 0 u from (hq.2 i).2) _
    simp [he]
  · simp only [f,empty_integral,Finset.prod_const,Finset.card_univ,Fintype.card_fin,one_mul,le_refl]

theorem unweighted_early :
    ∃ a : ℝ, Small a ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (z : Point) (u : ℝ), 2 ≤ u →
      storm {ω | early z (a/u^4) u (raw ω)} * ENNReal.ofReal u ≤ C := by
  obtain ⟨a,ha⟩ := small_exists
  obtain ⟨ε,hε,C,hC,h⟩ := (single_test 7 (id : Face (Fin 3))).priced (widthFactor_pos 7).le
  let b := min a (ε/2)
  have hb : 0 < b := lt_min ha.1.1 (by positivity)
  have hs : Small b :=
    ⟨⟨hb,(min_le_left _ _).trans ha.1.2⟩,
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (min_le_left _ _)) slope_nn).trans ha.2⟩
  refine ⟨b,hs,C*ENNReal.ofReal (2*b),ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top,?_⟩
  intro z u hu
  have hu' : 0 < u := by linarith
  have hh : 2*(b/u^4) ≤ ε := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have h₁ : 1 ≤ u^4 := one_le_pow₀ (by linarith)
    linarith [mul_le_mul_of_nonneg_left h₁ hε.le,show b ≤ ε/2 from min_le_right _ _]
  let d : Depth (Fin 3) := fun _ => 0
  have hd : causalDepth d := fun _ h => (Nat.lt_irrefl 0 h).elim
  have hv := h (oneRow (2*(b/u^4))) (fun _ => hh) d hd 0 (earlySet (b/u^4))
    (fun _ hy => hy.1) (fun x hx => ⟨hx.2,?_⟩)
  · rw [demand,Finset.range_zero,Finset.sum_empty,pow_zero,mul_one,costs_one] at hv
    refine (mul_le_mul_left (early_price z (b/u^4) u) _).trans
      ((mul_le_mul_left (mul_le_mul_left hv _) _).trans_eq ?_)
    rw [mul_assoc C,mul_assoc C,← ENNReal.ofReal_pow hu'.le,
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
  · exact fits_bands (locus_iff.mp hx.1).1 (J := ∅)
      (fun _ _ h => (Nat.lt_irrefl 0 h).elim) (fun _ h => (Finset.notMem_empty _ h).elim)

end RsaFormal.ForceFront.DiskDecision
