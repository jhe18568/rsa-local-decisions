import SoftShelteringPoissonRain.DiskDecision.ProbeMoment

/-! # Finite products of costs on disjoint raw neighborhoods -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {z : Point} {a : ℝ} {C : ℝ≥0∞} {S : Finset Point} {D : Sky}

theorem product_of_parts {f g : Sky → ℝ≥0∞} (hd : MeasurableSet D)
    (hf : Measurable (fun x => f (raw x))) (hg : Measurable (fun x => g (raw x)))
    (hl : ∀ X, f X = f (X ∩ D)) (hr : ∀ X, g X = g (X ∩ Dᶜ)) :
    (∫⁻ x, f (raw x)*g (raw x) ∂storm) =
      (∫⁻ x, f (raw x) ∂storm) * ∫⁻ x, g (raw x) ∂storm := by
  have hp := (cut_law_raw base hd).lintegral_comp hf
  have hq := (cut_law_raw base hd.compl).lintegral_comp hg
  have he : Measurable (fun u : Sample × Sample => f (raw u.1) * g (raw u.2)) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have hm := (separate_law base hd).lintegral_comp he
  rw [lintegral_prod_mul (f := fun x => f (raw x)) (g := fun x => g (raw x))
    hf.aemeasurable hg.aemeasurable] at hm
  simp only [separate,raw_cut,← hl,← hr] at hm hp hq
  exact hm.trans (congrArg₂ (· * ·) hp.symm hq.symm)

def apartSet (S : Finset Point) := (S : Set Point).Pairwise fun x y => 14 < euclid x y

def familyCost (a : ℝ) (z : Point) (S : Finset Point) (X : Sky) :=
  ∏ x ∈ S, probeCost a (x+z) X

theorem familyCost_meas (a z S) : Measurable (fun x => familyCost a z S (raw x)) :=
  Finset.measurable_fun_prod _ fun _ _ => probeCost_meas _ _

theorem familyCost_read (ha : Small a) (h : ∀ x ∈ S, space (ball (x+z) 7) ⊆ D)
    (X : Sky) : familyCost a z S X = familyCost a z S (X ∩ D) :=
  Finset.prod_congr rfl fun _ hx => probeCost_read ha (h _ hx) X

theorem family_integral (ha : Small a) (z) (hs : apartSet S) :
    (∫⁻ ω, familyCost a z S (raw ω) ∂storm) =
      ∏ x ∈ S, ∫⁻ ω, probeCost a (x+z) (raw ω) ∂storm := by
  induction S using Finset.induction_on with
  | empty => simp [familyCost]
  | @insert x S hx ih =>
    rw [apartSet,Finset.coe_insert,pairwise_insert] at hs
    let D := space (ball (x+z) 7)
    have hd : MeasurableSet D := (ball_meas _ _).preimage measurable_fst
    have hsub (y) (hy : y ∈ S) : space (ball (y+z) 7) ⊆ Dᶜ := by
      have he := (hs.2 y hy (fun e => hx (e.symm ▸ hy))).1
      intro p hp hq
      have ht := euclid_tri (x+z) p.1.2 (y+z)
      rw [add_shift,euclid_sym (x+z) p.1.2] at ht
      linarith [hp.2,hq.2]
    have hf (X) : familyCost a z (insert x S) X =
        probeCost a (x+z) X * familyCost a z S X := Finset.prod_insert hx
    simp_rw [hf]
    rw [product_of_parts hd (probeCost_meas a (x+z)) (familyCost_meas a z S)
      (probeCost_read ha (Subset.refl D)) (familyCost_read ha hsub),
      ih hs.1,Finset.prod_insert hx]

def families (I : Finset ℕ) := (I.biUnion probes).powerset.filter apartSet

def majorant (a : ℝ) (z : Point) (I : Finset ℕ) (X : Sky) :=
  ∑ S ∈ families I, familyCost a z S X

def majorantCost (C : ℝ≥0∞) (I : Finset ℕ) :=
  ∑ S ∈ families I, (probeBound C)^S.card

theorem majorant_finite (hc : C ≠ ⊤) (I) : majorantCost C I ≠ ⊤ :=
  ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.pow_ne_top (probeBound_finite hc)

theorem majorant_bound (ha : RiskBound a C) (z I) :
    (∫⁻ ω, majorant a z I (raw ω) ∂storm) ≤ majorantCost C I := by
  unfold majorant majorantCost
  rw [lintegral_finsetSum _ (fun _ _ => familyCost_meas _ _ _)]
  refine Finset.sum_le_sum fun S hs => ?_
  rw [family_integral ha.small z (Finset.mem_filter.mp hs).2,← Finset.prod_const]
  exact Finset.prod_le_prod fun x _ => probe_integrable ha _

theorem majorant_outside (ha : Small a) (z) {I : Finset ℕ} (hi : ∀ i ∈ I, 0 < i) :
    Measurable[outsideInfo z 0] (fun ω => majorant a z I (raw ω)) := by
  let D := (space (halo z (radius 0)))ᶜ
  have he (X : Sky) : majorant a z I X = majorant a z I (X ∩ D) := by
    refine Finset.sum_congr rfl fun S hs => familyCost_read ha (fun x hx => ?_) X
    obtain ⟨i,hI,hx'⟩ := Finset.mem_biUnion.mp
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1 hx)
    exact (probe_support z hx').trans (supportRing_halo z (hi i hI))
  have hm : Measurable (fun ω => majorant a z I (raw ω)) :=
    Finset.measurable_fun_sum _ fun S _ => familyCost_meas _ _ S
  intro B hb
  refine ⟨majorant a z I ⁻¹' B,?_,?_⟩
  · change MeasurableSet {ω | majorant a z I (raw ω ∩ D) ∈ B}
    simp_rw [← he]
    exact hb.preimage hm
  · ext ω
    change majorant a z I (raw ω ∩ D) ∈ B ↔ _
    rw [← he]; rfl

end RsaFormal.ForceFront.DiskDecision
