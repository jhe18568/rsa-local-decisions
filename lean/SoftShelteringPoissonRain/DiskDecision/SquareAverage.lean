import SoftShelteringPoissonRain.DiskDecision.SquareGrid

/-! # The paper's spatial average of the two tests in the square -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {s b T : ℝ}

def groundMass (d : Bool) (X : Sky) :=
  ∫⁻ u in padded 0, {a | test a d X}.indicator 1 u

def windowPrice (d : Bool) (b : ℝ) (X : Sky) :=
  ENNReal.ofReal (exp (-(squareMass X * b))) * groundMass d X

theorem windowPrice_eq (d) (hs : 0 ≤ s) (b) :
    (fun x => windowPrice d b (raw x)) =ᵐ[old plane s]
      fun x => ∫⁻ u in padded 0, slabPrice d s b u x := by
  filter_upwards [old_regular (arena 0) plane_meas s,old_support plane s] with x hr hx
  unfold windowPrice groundMass
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro u
  simp only [indicator,mem_ofPred_eq,Pi.one_apply,slabPrice,checkAt_eq d u hs hx hr]
  split <;> simp

theorem windowPrice_meas (d) (hs : 0 ≤ s) (b) :
    AEMeasurable (fun x => windowPrice d b (raw x)) (old plane s) := by
  have hm : Measurable (fun x => ∫⁻ u in padded 0, slabPrice d s b u x) :=
    ((slabPrice_joint d s b).comp measurable_swap).lintegral_prod_right'
  exact hm.aemeasurable.congr (windowPrice_eq d hs b).symm

theorem averaged_charge (d) (hs : 0 ≤ s) (b) :
    (∫⁻ u in padded 0, ∫⁻ x, slabPrice d s b u x ∂old plane s) =
      ∫⁻ x, windowPrice d b (raw x) ∂old plane s :=
  (lintegral_lintegral_swap (slabPrice_joint d s b).aemeasurable).trans
    (lintegral_congr_ae (windowPrice_eq d hs b).symm)

theorem square_average (z : Point) (d : Bool) (ht : 0 ≤ T) :
    let b := T/slotCount
    law plane (tail z d T) ≤ ∑ i : Slot, ∫⁻ x,
      ENNReal.ofReal (exp (-(squareMass (raw x) * b))) *
      (∫⁻ u in padded 0, {a | test a d (raw x)}.indicator 1 u)
      ∂old plane (beginAt i b) := by
  let b := T/slotCount
  let A := fun i : Slot => fun u => ∫⁻ x, slabPrice d (beginAt i b) b u x
    ∂old plane (beginAt i b)
  have hm (i) : Measurable (A i) := (slabPrice_joint _ _ _).lintegral_prod_right
  have h (u) : law plane (tail z d T) ≤ ∑ i, A i u := by
    have he := stationary_test u (z-u) d ht
    rw [add_sub_cancel] at he
    rw [he]
    exact square_grid u d ht
  have he := lintegral_mono (μ := volume.restrict (padded 0)) h
  rw [setLIntegral_const,padded_unit,mul_one,lintegral_finsetSum _ (fun i _ => hm i)] at he
  exact he.trans_eq (Finset.sum_congr rfl fun i _ =>
    averaged_charge d (beginAt_bounds i ht).1 b)

theorem pending_ground_area (hs : 0 ≤ s) :
    ∀ᵐ x ∂old plane s, groundMass true (raw x) =
      volume ({u | test u true (raw x)} ∩ padded 0) ∧
      ∀ h, Small h → lowField (1/2,1/2) (raw x) h →
      ∃ _ : Fintype ↥(holes (1/2,1/2) (raw x)), ∃ P,
        Represents (1/2,1/2) (raw x) h P ∧ Function.Injective P ∧
        groundMass true (raw x) ≤ ENNReal.ofReal (8*π*
          ((∑ D : ↥(holes (1/2,1/2) (raw x)), holeDiam D.val) +
            ∑ D, ∑ E, euclid (P D) (P E))) := by
  filter_upwards [old_regular (arena (1/2,1/2)) plane_meas s,old_support plane s] with x hr hx
  refine ⟨ground_set_integral true hs hx hr _,fun h hh hl => ?_⟩
  exact ⟨(holes_finite hr hh hl).fintype,ground_integral hr hh hl unit_in (padded_meas _)⟩

end RsaFormal.ForceFront.DiskDecision
