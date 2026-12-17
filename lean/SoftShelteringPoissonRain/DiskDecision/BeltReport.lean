import SoftShelteringPoissonRain.DiskDecision.BeltReadout

/-! # Hard-core table aggregation for the annular moments with a separate cutoff for each tuple -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {I : Finset ℕ} {i n : ℕ} {z : Point} {F : Query} {C : ℝ≥0∞}

def ComparisonBound (I : Finset ℕ) (K : ℝ≥0∞) :=
  ∀ (z : Point) (i n : ℕ) (y : Fin n) (J : Finset (Fin n)) (A : Set (Table (Fin n))),
    MeasurableSet A → y ∈ J →
    (∫⁻ ω, beltTerm z I i y J A ω ∂storm) ≤ K * weightedIntegral z i y J A

theorem bound_exists (hI : enough I) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ComparisonBound I K := by
  obtain ⟨K,hK,h⟩ := interior_comparison I hI.1
  refine ⟨1+K,ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,hK⟩,?_⟩
  intro z i n y J A ha hy
  have hm := beltPoses_meas ha z i J
  have hl : ∀ x ∈ beltPoses z i J A, Layout z i J x := fun _ hx => hx.2.1
  have hu : InnerTimes J (1 : RowT n → ℝ≥0∞) := fun _ _ _ _ => rfl
  rcases Nat.eq_zero_or_pos i with hi|hi
  · subst i
    simp only [beltTerm,ite_true,weightedIntegral,tilt]
    rw [add_mul,one_mul,mul_comm K]
    exact (h z n y J _ _ hm hl hy measurable_one hu).trans le_add_self
  · simp only [beltTerm,ite_eq_right hi.ne']
    exact (annular_comparison hi (tilt i) hm hl hy measurable_one hu).trans
      (le_mul_of_one_le_left' le_self_add)

def indexCovers (z : Point) (I : Finset ℕ) (F : Query) (c : SlotIndex i)
    (g : Sample → ℝ≥0∞) :=
  ∀ ω, Distinct (raw ω) → ∀ q : RowT c.val.1,
    prefixRows z i c.val.2.1 q (raw ω) →
    poseTable q ∈ beltPoses z i c.val.2.2 (F c.val.1 c.val.2.1) →
    g ω = timeWeight (q c.val.2.1).2 * beltWeight z I (raw ω) (q c.val.2.1).2 i

def pricedBelts (I : Finset ℕ) (F : Query) (C : ℝ≥0∞) :=
  ∀ i ∈ insert 0 I, ∀ n ≤ capacityAt i, ∀ y : Fin n, PricedAt i y (F n y) C

theorem index_term {K} (hk : ComparisonBound I K) (h : pricedBelts I F C)
    (z) (hi : i ∈ insert 0 I) (c : SlotIndex i) :
    ∃ g : Sample → ℝ≥0∞, Measurable g ∧ indexCovers z I F c g ∧
      (∫⁻ ω, g ω ∂storm) ≤ K*C := by
  obtain ⟨A,ha,he,hb⟩ := h i hi c.val.1 (Nat.le_of_lt_succ c.val.1.isLt) c.val.2.1
  refine ⟨_,beltTerm_meas ha z I i c.val.2.1 c.val.2.2,?_,
    (hk z i _ _ _ A ha c.property.1).trans
      (mul_le_mul_right (hb _ c.property.1 c.property.2.1 z) _)⟩
  exact fun _ hd _ hr hp => beltTerm_eq I hd ha hr (poses_enlarge he hp)

abbrev BeltIndices (I : Finset ℕ) := (i : ↥(insert 0 I)) × SlotIndex i.val

theorem envelope_exists (hI : enough I) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (F : Query) (C : ℝ≥0∞), pricedBelts I F C → ∀ z,
      ∃ g : Sample → ℝ≥0∞, Measurable g ∧ (∫⁻ ω, g ω ∂storm) ≤ K*C ∧
        ∀ᵐ ω ∂storm, ∀ p, Mention F z (raw ω) p → timeWeight p.2 ≤ g ω := by
  obtain ⟨K,hK,h⟩ := bound_exists hI
  refine ⟨(Fintype.card (BeltIndices I) : ℝ≥0∞)*K,
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hK,?_⟩
  intro F C hc z
  choose g hm hv hp using fun u : BeltIndices I => index_term h hc z u.1.property u.2
  refine ⟨fun ω => ∑ u, g u ω,Finset.measurable_fun_sum _ (fun u _ => hm u),?_,?_⟩
  · rw [lintegral_finsetSum _ fun u _ => hm u]
    refine (Finset.sum_le_sum (fun u _ => hp u)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]
  filter_upwards [distinct univ,plane_regular z,generic_marks] with ω hd hr hg
  intro p hF
  obtain ⟨i,hi,hw⟩ := unweight hr hI p.2
  obtain ⟨c,q,he,hq,ha⟩ := hF.belt_table i hr hg
  let u : BeltIndices I := ⟨⟨i,hi⟩,c⟩
  refine le_trans ?_ (Finset.single_le_sum (f := fun v => g v ω) (fun _ _ => bot_le)
    (Finset.mem_univ u))
  rw [hv u ω hd q hq ha,he]
  exact le_mul_of_one_le_right' hw

theorem SummableBelts.moment {α : Type} {Q : (α → ℝ) → Query}
    {B : (α → ℝ) → ℝ≥0∞} (h : SummableBelts Q B) (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ w, Tiny w ε → ∀ z (R : Rule n) t,
      R.Borel → R.Local z → Measurable t → R.Records z t (Q w) →
      moment R t ≤ C * B w := by
  obtain ⟨I,hI⟩ := enough_exists
  obtain ⟨K,hK,hk⟩ := envelope_exists hI
  obtain ⟨ε,he,C,hC,hb⟩ := h.uniform (insert 0 I)
  refine ⟨ε,he,cap n*(K*C),ENNReal.mul_ne_top (cap_finite n)
    (ENNReal.mul_ne_top hK hC),?_⟩
  intro w hw z R t hR hl ht hr
  obtain ⟨g,_,hu,hg⟩ := hk (Q w) (C*B w) (hb w hw) z
  rw [DiskDecision.moment,average_transfer hR measurable_id (timeWeight_meas.comp ht),
    mul_assoc (cap n),mul_assoc K]
  refine le_trans ?_ (mul_le_mul_right hu (cap n))
  rw [← lintegral_const_mul' _ _ (cap_finite n)]
  apply lintegral_mono_ae
  filter_upwards [plane_regular z,hg] with ω hx he
  apply tally_le hx hl
  intro q hq
  obtain ⟨p,hp,eq⟩ := hr _ hx q hq
  rw [id,Function.comp_apply,eq]
  exact he p hp

end RsaFormal.ForceFront.DiskDecision
