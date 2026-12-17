import SoftShelteringPoissonRain.Midpoint.Weight

/-! # An accepted mark pinned at zero leaves a normalised exterior law -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Midpoint
open Window

variable {P : Type*} [MeasurableSpace P] {W : Window P} {n : ℕ}

variable (W)

/-- The full-time hole of the uncut chronological process, including all
poses for which no accepted mark conflicts. -/
theorem hole_exposure (a : Record P) :
    W.spacetime.real (hole W.C univ a) = exposure W a := by
  have hm : MeasurableSet (hole W.C univ a) := (hole_meas W.C _ MeasurableSet.univ).preimage
    (measurable_prodMk_right (y := a))
  rw [Measure.real,spacetime,Measure.prod_apply hm, exposure,
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (fun p => ((W.full.block a).bounds p).1))
      (W.full.block a).meas.aestronglyMeasurable]
  congr 1
  apply lintegral_congr
  intro p
  have he := hole_fiber (W.left p + 1) W.full a p
  rw [ite_eq_left (lt_add_one _)] at he
  refine Eq.trans ?_ he
  rw [time,Measure.restrict_apply' measurableSet_Ioo,Measure.restrict_apply' measurableSet_Ioo]
  congr 1
  ext t
  simp [hole,active,full,and_assoc,and_comm,and_left_comm]

def exterior (p : P) := {q : Drop P | ¬ W.C.hit q.1 p}

theorem exterior_meas (p : P) : MeasurableSet (exterior W p) :=
  W.C.meas.compl.preimage (measurable_fst.prodMk measurable_const)

/-- Freezing one accepted time at 0 eliminates all the slices of its
conflicting poses. Equality of holes is a.e. because the physical rain has
strictly positive time, although the frozen mark itself is at zero. -/
theorem pin_exposure (v : Row P (n+1)) (i : Fin (n+1)) (p : P) :
    exposure W (changeTime v i p 0) =
      W.spacetime.real (hole W.C (exterior W p) (rest v i)) := by
  rw [← hole_exposure]
  apply measureReal_congr
  filter_upwards [W.ae_time] with q hq
  apply propext
  change (q ∈ univ ∧ ∀ j : Fin (n+1), W.C.hit q.1 (Function.update v i (p,(0:ℝ)) j).1 →
    q.2 ≤ (Function.update v i (p,(0:ℝ)) j).2) ↔ _
  rw [Fin.forall_iff_succAbove i]
  simp [hole,exterior,rest,Fin.succAbove_ne,hq.1.not_ge]

theorem pin_compatible (v : Row P (n+1)) (i : Fin (n+1)) (p : P) :
    compatible W.C (changeTime v i p 0) ↔
      compatible W.C (rest v i) ∧ inside (exterior W p) (rest v i) := by
  have he : rest (Function.update v i (p,(0:ℝ))) i = rest v i := by
    simp [rest, Fin.succAbove_ne]
  rw [changeTime,compatible_delete,he,Function.update_self]
  rfl

/-- The integrand on the remaining row. This uses the same hole and
compatibility definitions as the proved greedy density formula. -/
def pinned (p : P) (a : Record P) :=
  if compatible W.C a ∧ inside (exterior W p) a then
    ENNReal.ofReal (Real.exp (-W.spacetime.real (hole W.C (exterior W p) a))) else 0

theorem pinned_meas : Measurable (fun z : P × Record P => pinned W z.1 z.2) := by
  have hi : MeasurableSet {z : P × Record P | inside (exterior W z.1) z.2} := by
    apply measurable_cloud_sections
    intro k
    change MeasurableSet {z : P × Row P k | ∀ i, ¬W.C.hit (z.2 i).1 z.1}
    exact (Measurable.forall fun i =>
      W.C.meas.compl.mem.comp (((measurable_pi_apply i).comp measurable_snd).fst.prodMk
        measurable_fst)).setOf
  have hu : MeasurableSet {z : (P × Record P) × Drop P |
      z.2 ∈ hole W.C (exterior W z.1.1) z.1.2} := by
    have he := (hole_meas W.C _ MeasurableSet.univ).preimage
      (show Measurable (fun z : (P × Record P) × Drop P => (z.2,z.1.2))
        from measurable_snd.prodMk measurable_fst.snd)
    have hc := W.C.meas.compl.preimage
      (show Measurable (fun z : (P × Record P) × Drop P => (z.2.1,z.1.1))
        from measurable_snd.fst.prodMk measurable_fst.fst)
    convert hc.inter he using 1
    ext z
    simp [hole,exterior]
  exact Measurable.ite (((compatible_meas W.C).preimage measurable_snd).inter hi)
    (measurable_measure_prodMk_left (ν := W.spacetime) hu).ennreal_toReal.neg.exp.ennreal_ofReal
    measurable_const

theorem pin_factor (v : Row P (n+1)) (i : Fin (n+1)) (p : P) :
    ENNReal.ofReal (layer W univ (Function.update v i (p,0))) = pinned W p (rest v i) := by
  change ENNReal.ofReal (densityAt W univ (changeTime v i p 0)) = _
  simp only [densityAt,mem_univ,and_true,pin_compatible,pin_exposure,pinned]
  split <;> simp

/-- This is a fresh application of the greedy density theorem, now with
the entire conflict region of p removed from the proposal domain. -/
theorem pinned_mass [Inhabited P] (p : P) :
    (∫⁻ a, pinned W p a ∂tables W.spacetime) = 1 := by
  have he := density W.C (exterior W p) W.spacetime (exterior_meas W p)
    W.no_time_atoms (F := fun _ => 1) measurable_const
  simpa only [pinned,lintegral_const,measure_univ,one_mul] using he.symm

def boundary (a : Record P) := ∑ i, cost W (excluded W) (layer W univ) i a.2

theorem boundary_meas : Measurable (boundary W) :=
  measurable_on_layers fun k => Finset.measurable_fun_sum
    (f := fun (i : Fin k) v => cost W (excluded W) (layer W univ) i v) Finset.univ
    fun i _ => cost_meas (excluded_meas W) (layer_meas W MeasurableSet.univ) i

theorem cost_nonneg (v : Row P n) (i : Fin n) :
    0 ≤ cost W (excluded W) (layer W univ) i v :=
  (cost_bounds (excluded_bounds W) (layer_bounds W univ) i v).1

theorem boundary_nonneg (a : Record P) : 0 ≤ boundary W a :=
  Finset.sum_nonneg fun i _ => cost_nonneg W a.2 i

private def fee (z : Drop P × Record P) :=
  ENNReal.ofReal (excluded W z.1.1 / W.T) * pinned W z.1.1 z.2

private theorem fee_meas : Measurable (fee W) :=
  (((excluded_meas W).comp measurable_fst.fst).div_const _).ennreal_ofReal.mul
    ((pinned_meas W).comp (measurable_fst.fst.prodMk measurable_snd))

private theorem boundary_delete (a : Record P) :
    ENNReal.ofReal (boundary W a) = deletionSum (fun n z => fee W (z.1,⟨n,z.2⟩)) a := by
  obtain ⟨k,v⟩ := a
  cases k with
  | zero => simp [boundary,deletionSum]
  | succ k =>
    rw [boundary,ENNReal.ofReal_sum_of_nonneg (fun i _ => cost_nonneg W v i),deletionSum]
    apply Finset.sum_congr rfl
    intro i _
    rw [cost,ENNReal.ofReal_mul (div_nonneg (excluded_bounds W _).1 W.pos.le),pin_factor]
    rfl

/-- The single factor n from the choice of a frozen label cancels the
factorial via Mecke. The other labels, summed over all lengths, cost one. -/
theorem boundary_total [Inhabited P] :
    (∫⁻ a, ENNReal.ofReal (boundary W a) ∂tables W.spacetime) =
      ENNReal.ofReal (∫ p, excluded W p ∂W.μ) := by
  simp_rw [boundary_delete]
  rw [tables_mecke W.spacetime (fee_meas W)]
  simp only [fee,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,pinned_mass,mul_one]
  have he := ofReal_integral_eq_lintegral_ofReal
    (bounded_integrable (μ := W.μ) (excluded_meas W) (excluded_bounds W))
    (Filter.Eventually.of_forall fun p => (excluded_bounds W p).1)
  rw [he,spacetime,lintegral_prod (fun q => ENNReal.ofReal (excluded W q.1/W.T))
    (((excluded_meas W).comp measurable_fst).div_const _).ennreal_ofReal.aemeasurable]
  apply lintegral_congr
  intro p
  have ht : W.time univ = ENNReal.ofReal W.T :=
    (ENNReal.ofReal_toReal (measure_ne_top W.time univ)).symm.trans (congrArg _ W.time_mass)
  dsimp only
  rw [lintegral_const,ht,← ENNReal.ofReal_mul (div_nonneg (excluded_bounds W p).1 W.pos.le),
    div_mul_cancel₀ _ W.pos.ne']

end RsaFormal.ForceFront.Midpoint
